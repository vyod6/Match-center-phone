import json
import urllib.error
import urllib.request
from datetime import datetime, timedelta, timezone
from pathlib import Path

EET_TZ = timezone(timedelta(hours=2))

LEAGUES = [
    ("eng.1", "Premier League", "Sport 1", "Anis Sport 1"),
    ("esp.1", "LaLiga", "One", "Anis Sport 1"),
    ("ita.1", "Serie A", "One 2", "Anis Italy 1"),
    ("uefa.champions", "Champions League", "5 Gold", "Anis Sport 1"),
    ("uefa.europa", "Europa League", "Sport 1", "Anis Sport 2"),
    ("ger.1", "Bundesliga", "Sport 2", "Anis DE 1"),
    ("fra.1", "Ligue 1", "5 Sport", "Anis Sport 3"),
    ("caf.champions", "CAF Champions League", "Sport 1", "Anis Sport 1"),
    ("ksa.1", "Saudi Pro League", "Sport 1", "Anis Thm8h 1"),
]

ESPN_SCOREBOARD_URL = (
    "https://site.api.espn.com/apis/site/v2/sports/soccer/{slug}/scoreboard?dates={date}"
)


def format_match_time(event: dict, today_date) -> str:
    raw_date = event.get("date", "")
    if raw_date:
        try:
            dt = datetime.fromisoformat(raw_date.replace("Z", "+00:00")).astimezone(EET_TZ)
            if dt.date() == today_date:
                return dt.strftime("%H:%M")
            return dt.strftime("%d/%m %H:%M")
        except ValueError:
            pass
    status = event.get("status", {}).get("type", {})
    return status.get("shortDetail") or status.get("detail") or ""


def extract_match_title(event: dict) -> str:
    competitions = event.get("competitions") or []
    if competitions:
        competitors = competitions[0].get("competitors") or []
        home = next(
            (c.get("team", {}).get("displayName") for c in competitors if c.get("homeAway") == "home"),
            None,
        )
        away = next(
            (c.get("team", {}).get("displayName") for c in competitors if c.get("homeAway") == "away"),
            None,
        )
        if home and away:
            return f"{home} vs {away}"
    return (event.get("name") or event.get("shortName") or "").strip()


def fetch_league_matches(
    slug: str,
    league_name: str,
    amos: str,
    anis: str,
    date_str: str,
    today_date,
) -> list:
    url = ESPN_SCOREBOARD_URL.format(slug=slug, date=date_str)
    req = urllib.request.Request(
        url,
        headers={"User-Agent": "Mozilla/5.0 (compatible; MatchSyncUVC/1.0)"},
    )
    try:
        with urllib.request.urlopen(req, timeout=12) as resp:
            status_code = resp.getcode()
            data = json.loads(resp.read().decode("utf-8"))
    except urllib.error.HTTPError as e:
        print(f"[{league_name} ({slug}) | {date_str}] HTTP {e.code} error: {e.reason}")
        return []
    except Exception as e:
        print(f"[{league_name} ({slug}) | {date_str}] Exception: {type(e).__name__}: {e}")
        return []

    events = data.get("events") or []
    print(f"[{league_name} ({slug}) | {date_str}] HTTP {status_code} - {len(events)} event(s) found")

    results = []
    for event in events:
        title = extract_match_title(event)
        if not title:
            continue
        results.append(
            {
                "title": title,
                "league": league_name,
                "time": format_match_time(event, today_date),
                "amos": amos,
                "anis": anis,
            }
        )
    return results


def main() -> None:
    now_eet = datetime.now(EET_TZ)
    today_date = now_eet.date()
    dates_to_fetch = [
        now_eet.strftime("%Y%m%d"),
        (now_eet + timedelta(days=1)).strftime("%Y%m%d"),
    ]
    print(f"Fetching ESPN matches for dates: {dates_to_fetch} (EET)")

    all_matches = []
    seen_keys = set()

    for date_str in dates_to_fetch:
        for slug, league_name, amos, anis in LEAGUES:
            fetched = fetch_league_matches(slug, league_name, amos, anis, date_str, today_date)
            for match in fetched:
                dedup_key = (match["title"].lower(), match["time"])
                if dedup_key not in seen_keys:
                    seen_keys.add(dedup_key)
                    all_matches.append(match)

    payload = {
        "updated_at": now_eet.isoformat(timespec="seconds"),
        "matches": all_matches,
    }

    output_path = Path(__file__).resolve().parent.parent / "matches.json"
    output_path.write_text(json.dumps(payload, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print(f"Saved {len(all_matches)} unique match(es) to {output_path}")


if __name__ == "__main__":
    main()
