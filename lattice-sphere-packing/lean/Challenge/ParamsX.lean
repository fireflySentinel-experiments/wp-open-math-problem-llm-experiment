module

public import Mathlib

@[expose] public section

open Module Real
noncomputable section
namespace SpherePack
namespace X

def Cstar : ℝ := 3 * (169 * π / 336) ^ ((1 : ℝ) / 3)

def Td (d : ℕ) : ℝ := Real.log d

def Hd (d : ℕ) : ℝ := Real.log (Td d)

def Rd (d : ℕ) : ℝ := Td d ^ ((2 : ℝ) / 3) * Hd d ^ ((1 : ℝ) / 3)

end X
end SpherePack
