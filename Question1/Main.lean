import Ascent

def main : IO Unit := do
  IO.println "HippaLove Team | Question 1 | Local geometry and orbital mechanics"
  Ascent.ExactFrame.run
  Ascent.runNumerics
  Ascent.Coast.run
  IO.println "PASS | Question 1"
