module

public import SpherePack.SetupX

@[expose] public section

open Module Real
noncomputable section
namespace SpherePack
namespace X

def Cstar : ℝ := 3 * (169 * π / 336) ^ ((1 : ℝ) / 3)

def Td (d : ℕ) : ℝ := Real.log d

def Hd (d : ℕ) : ℝ := Real.log (Td d)

def Rd (d : ℕ) : ℝ := Td d ^ ((2 : ℝ) / 3) * Hd d ^ ((1 : ℝ) / 3)

def xstar : ℝ := (2 * π / 91) ^ ((1 : ℝ) / 3)

def Pl (l : ℕ) : ℝ := ∏ i ∈ Finset.Icc 2 l, (2 * (i : ℝ)) / (2 * (i : ℝ) - 1)

def lcmUpTo (m : ℕ) : ℕ := (Finset.Icc 1 m).lcm id

structure PX where
  c : Config
  T : ℝ
  L : ℝ
  eps : ℝ
  CX : ℝ
  R : ℕ → ℕ
  R0 : ℕ
  Rm1 : ℕ

namespace PX
variable (Pm : PX)

def H : ℝ := Real.log Pm.T
def w : ℝ := 1 / Real.log Pm.H
def Lp : ℝ := Pm.L + Pm.w
def Xw : ℝ := Pm.CX * Pm.T ^ ((2 : ℝ) / 3) * Pm.H ^ ((1 : ℝ) / 3) * Real.log Pm.H
def B0 : ℝ := (Pm.T / Pm.L) ^ ((1 : ℝ) / 3)
def K : ℝ := Pm.B0 / xstar
def D : ℝ := Pm.K * Pm.L
def Q : ℝ := Real.exp Pm.D
def hstar : ℕ := ⌊Pm.L / 100⌋₊
def Dh : ℕ := lcmUpTo Pm.hstar
def E : ℝ := 2 * Pm.Dh * Pm.Lp
def bstar : ℕ := ⌈Pm.K ^ 2 / (Pm.hstar : ℝ) ^ 2⌉₊
def lam : ℝ := Real.log (Pm.K / Real.log Pm.K) / (2 * Pm.L)
def Lj (j : Fin Pm.c.n) : ℝ := Real.log (Pm.c.p j)

def Aj (j : Fin Pm.c.n) : ℝ := (Pm.c.p j : ℝ) ^ (Pm.c.k j) - 1

def Kp : ℝ := Pm.K + 3 * Pm.E / Pm.L

def FF (l : ℕ) : ℝ := Pm.Kp * Pl l + 16 * l

def betaF (l : ℕ) : ℝ := Real.exp (-(4 * Pm.L) - (if l = 2 then 2 * Pm.E else 0))

def sF (l : ℕ) (j : Fin Pm.c.n) : ℕ := ⌈(Pm.FF l / l + 1) * Pm.L / (2 * Pm.Lj j)⌉₊

def sB (l : ℕ) (Fprev : ℝ) : ℕ := ⌈(Fprev / ((l : ℝ) - 1) + 10 / Pm.L) / 2⌉₊

def deltaB (l : ℕ) (Fprev : ℝ) : ℝ := min 1 (2 * Pm.sB l Fprev - Fprev / ((l : ℝ) - 1)) / 16

def betaB (l : ℕ) (δprev : ℝ) : ℝ := Pm.eps * ((l : ℝ) - 1) * δprev / Pm.c.n

def aB (l : ℕ) (Fprev δprev : ℝ) : ℝ :=
  Pm.sB l Fprev * Pm.Lp / Pm.L + Pm.lam + Real.log (4 / Pm.betaB l δprev) / Pm.L

def layer : ℕ → ℝ × ℝ
  | 0 => (0, 0)
  | 1 => (Pm.K, 1 / 8)
  | (l + 2) =>
    let prev := layer (l + 1)
    if l + 2 ≤ Pm.bstar then (Pm.FF (l + 2), 1 / 8)
    else (prev.1 + Pm.aB (l + 2) prev.1 prev.2, Pm.deltaB (l + 2) prev.1)

def F (l : ℕ) : ℝ := (Pm.layer l).1
def delta (l : ℕ) : ℝ := (Pm.layer l).2

def beta (l : ℕ) : ℝ := if l ≤ Pm.bstar then Pm.betaF l else Pm.betaB l (Pm.delta (l - 1))

def s (l : ℕ) (j : Fin Pm.c.n) : ℕ :=
  if l ≤ Pm.bstar then Pm.sF l j else Pm.sB l (Pm.F (l - 1))

def z (l : ℕ) (j : Fin Pm.c.n) : ℝ :=
  if l = 1 then Pm.c.k j * Pm.Lj j / Pm.L + 1 / 4
  else if l ≤ Pm.bstar then 2 * (Pm.sF l j : ℝ) * Pm.Lj j / Pm.L - 1 / 8
  else 2 * Pm.sB l (Pm.F (l - 1)) - Pm.delta l

def U : ℕ := ⌈Pm.T ^ (8 : ℕ) * Real.exp (4 * Pm.E)⌉₊ * lcmUpTo ⌈Pm.K⌉₊

def u (I : Finset (Fin Pm.c.n)) : ℕ :=
  if I.card ≤ 1 then Pm.U
  else Pm.U * ⌊Real.exp (-Pm.F I.card * Pm.L) * ∏ j ∈ I, Pm.Aj j⌋₊

end PX

namespace Config
variable (c : Config)

def pre (b : ℕ) (hb : b ≤ c.n) : Config where
  n := b
  p := fun j => c.p (Fin.castLE hb j)
  prime := fun _j => c.prime _
  odd := fun _j => c.odd _
  inj := fun _ _ h => Fin.castLE_injective hb (c.inj h)
  k := fun j => c.k (Fin.castLE hb j)
  one_le_k := fun _j => c.one_le_k _

def trivFull (b : ℕ) (hb : b ≤ c.n) (i : (c.pre b hb).Comp) : Finset (Fin c.n) :=
  ((c.pre b hb).trivSet i).map (Fin.castLEEmb hb)

def ext (b : ℕ) (hb : b ≤ c.n) (i : (c.pre b hb).Comp) : c.Comp :=
  fun j => if h : j.val < b then i ⟨j.val, h⟩ else none

def secPre (b : ℕ) (hb : b ≤ c.n) (S : Finset c.Comp) : Finset (c.pre b hb).Comp :=
  Finset.univ.filter (fun i => c.ext b hb i ∈ S)

def TrivFrom (b : ℕ) (i : c.Comp) : Prop := ∀ j : Fin c.n, b ≤ j.val → i j = none

instance (b : ℕ) (i : c.Comp) : Decidable (c.TrivFrom b i) := by unfold TrivFrom; infer_instance

def fiberSum (Hs : (j : Fin c.n) → Finset (Fin c.n) → Finset (Line (c.p j) (c.k j)) → Bool → ℝ)
    (S : Finset c.Comp) : ℝ :=
  ∑ j, ∑ i' ∈ Finset.univ.filter (fun i' : c.Comp => i' j = none),
    (c.adim i' : ℝ) * Hs j (c.trivSet i')
      (Finset.univ.filter (fun ℓ => Function.update i' j (some ℓ) ∈ S)) (decide (i' ∈ S))

end Config

namespace PX
variable (Pm : PX)

def multPre (b : ℕ) (hb : b ≤ Pm.c.n) (i : (Pm.c.pre b hb).Comp) : ℕ := Pm.u (Pm.c.trivFull b hb i)

def Cb (b : ℕ) (hb : b ≤ Pm.c.n) : ℕ := (Pm.c.pre b hb).dS (Pm.multPre b hb) Finset.univ

def mult (i : Pm.c.Comp) : ℕ :=
  (∑ b ∈ Finset.Icc 1 Pm.c.n, if Pm.c.TrivFrom b i then Pm.R b * Pm.u ((Finset.univ.filter
      (fun j : Fin Pm.c.n => j.val < b ∧ i j = none))) else 0) +
    if i = Pm.c.allTriv then Pm.R0 * Pm.U + Pm.Rm1 else 0

def Good (d : ℕ) : Prop :=
  Pm.T = Real.log d ∧ 1 ≤ Pm.CX ∧ 0 < Pm.eps ∧ Pm.eps ≤ 1 / 16 ∧ 1 ≤ Pm.c.n ∧
  (∀ j, Pm.Xw ≤ Pm.c.p j ∧ (Pm.c.p j : ℝ) ≤ 16 * Pm.Xw ∧ Pm.L ≤ Pm.Lj j ∧ Pm.Lj j ≤ Pm.L + Pm.w) ∧
  (∀ j, Pm.c.k j = Pm.Dh * ⌊Pm.D / Pm.Lj j / Pm.Dh⌋₊) ∧
  (Pm.T - 11 * Pm.D ≤ ∑ j, (Pm.c.k j : ℝ) * Pm.Lj j) ∧
  (∑ j, (Pm.c.k j : ℝ) * Pm.Lj j ≤ Pm.T - 10 * Pm.D) ∧
  d = (∑ b ∈ (Finset.Icc 1 Pm.c.n).attach,
        Pm.R b * Pm.Cb b (Finset.mem_Icc.mp b.2).2) + Pm.R0 * Pm.U + Pm.Rm1 ∧
  Pm.R Pm.c.n = d / Pm.Cb Pm.c.n le_rfl ∧
  ((∑ b ∈ Finset.Ico 1 Pm.c.n, Pm.R b) + Pm.R0 + Pm.Rm1 : ℝ) ≤ 4 * Pm.c.n * Pm.Q + Pm.U

end PX
end X
end SpherePack
