// Gives each frame the height of its page, up to a limit, once the page has drawn itself.
const LIMIT = 860;

function fit(frame) {
  const page = frame.contentDocument;
  if (!page?.body) return;
  const measure = () => {
    if (!frame.offsetParent) return;
    const height = page.documentElement.scrollHeight;
    if (height > 80) frame.style.height = `${Math.min(height + 2, LIMIT)}px`;
  };
  measure();
  for (const wait of [150, 600, 1500]) setTimeout(measure, wait);
}

for (const frame of document.querySelectorAll(".live-view iframe")) {
  frame.addEventListener("load", () => fit(frame));
  if (frame.contentDocument?.readyState === "complete") fit(frame);
}
// a frame in a closed tab has no height until its tab is opened
document.addEventListener("change", (event) => {
  if (event.target.closest?.(".sd-tab-set"))
    for (const frame of event.target.closest(".sd-tab-set").querySelectorAll("iframe")) fit(frame);
});
