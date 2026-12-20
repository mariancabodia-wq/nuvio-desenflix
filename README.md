# nuvio-desenflix

Standalone Nuvio provider for Romanian-dubbed animated movies and series from `desenflix.online`.

- Pure JavaScript (Hermes/QuickJS friendly, no `async/await`, no Node-only crypto modules, no lingering `setTimeout` guard timers).
- Exact TMDB / IMDb ID verification against candidate pages.
- Pure-JS Byse PoW solver with in-memory token caching and pure-JS AES-GCM decryption.
