import SHA4Guest

/-! SYSCOIN. Execute the proved inventory predicate on the selected pair.
The driver and reading bytes from disk are outside the Lean kernel. -/
def main (args : List String) : IO Unit := do
  let [binPath, textPath] := args | throw (IO.userError "Expected app.bin and app.text")
  let bin ← IO.FS.readBinFile binPath
  let text ← IO.FS.readBinFile textPath
  unless V33.Group4.Guest.accepts bin text do
    throw (IO.userError "The loaded text or 0x7d2 instruction inventory changed")
  IO.println s!"PASS {text.size / 4} instruction words, {V33.Group4.sites.length} SHA group4 sites"
