// Light and dark mode, and the zoom on phones (the size on computers is set in assets/css/style.css).
// Every visitor starts in light mode, whatever mode their device uses. The moon/sun button in
// the top bar switches to the other mode, and the browser remembers that choice on every page
// of the site and on later visits, until the visitor presses the button again.
// Each page loads this file at the top of <head> (without "defer"), after its viewport tag,
// so a remembered choice and the phone zoom are applied before the page is drawn.

// Phones: pages are shown at 100%, the normal size on a phone, except the paper pages (the
// pages under papers/), which are shown at 95% so that a little more of each formula fits on
// the screen. 1 = 100%, 0.95 = 95%. Only devices whose shorter side is below 600 CSS pixels
// count as phones; tablets keep 100%, and computers ignore the viewport tag.
// The visitor can still zoom in and out with two fingers.
(function () {
  var PHONE_ZOOM = 1;
  var PAPER_PHONE_ZOOM = 0.95;
  var shortSide = Math.min(window.screen.width || 0, window.screen.height || 0);
  if (!shortSide || shortSide >= 600) return;
  var zoom = /\/papers\//.test(window.location.pathname) ? PAPER_PHONE_ZOOM : PHONE_ZOOM;
  var viewport = document.querySelector('meta[name="viewport"]');
  if (viewport) viewport.setAttribute('content', 'width=device-width, initial-scale=' + zoom);
})();

(function () {
  var root = document.documentElement;

  // The remembered mode: 'dark' after the visitor picked it, otherwise 'light';
  // null when the browser blocks the storage (then the page keeps its mode).
  function saved() {
    try { return localStorage.getItem('theme') === 'dark' ? 'dark' : 'light'; }
    catch (e) { return null; }
  }

  function show(mode) {
    if (mode === 'dark') root.setAttribute('data-theme', 'dark');
    else root.removeAttribute('data-theme');
  }

  // Apply the remembered mode right away (light when there is none).
  show(saved() || 'light');

  // A page shown again with the Back button, or still open in another tab, takes the
  // latest choice too.
  function refresh() { var mode = saved(); if (mode) show(mode); }
  window.addEventListener('pageshow', function (e) { if (e.persisted) refresh(); });
  window.addEventListener('storage', function (e) { if (e.key === 'theme' || e.key === null) refresh(); });

  document.addEventListener('DOMContentLoaded', function () {
    var button = document.querySelector('.theme-toggle');
    if (!button) return;

    button.addEventListener('click', function () {
      var next = root.getAttribute('data-theme') === 'dark' ? 'light' : 'dark';

      root.classList.add('theme-transition');
      window.setTimeout(function () { root.classList.remove('theme-transition'); }, 400);

      show(next);

      try {
        if (next === 'dark') localStorage.setItem('theme', 'dark');
        else localStorage.removeItem('theme');
      } catch (e) { /* storage blocked: the choice lasts until the visitor leaves the page */ }
    });
  });
})();
