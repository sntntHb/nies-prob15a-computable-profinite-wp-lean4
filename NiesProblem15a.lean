/-
  Formalization of the affirmative resolution of Andre Nies's Problem 15(a)
  from "Open Problems in Computability Theory and Descriptive Set Theory"
  (arXiv:2507.03972, Section 6 "Andre Nies", Problem 15(a), L356-362).

  Standalone pure Lean 4 (v4.36.0), zero external imports, zero custom axioms.
-/

set_option linter.unusedVariables false

namespace Nies15a

/-! ## Section 1: Cantor Pairing -/

def tri (n : Nat) : Nat := n * (n + 1) / 2

def pair (x y : Nat) : Nat := tri (x + y) + y

private theorem tri_succ (n : Nat) : tri (n + 1) = tri n + (n + 1) := by
  unfold tri
  have h : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by
    have h1 : (n + 1) * (n + 1 + 1) = (n + 1) * n + (n + 1) * 2 := Nat.mul_add (n + 1) n 2
    rw [Nat.mul_comm (n + 1) n, Nat.mul_comm (n + 1) 2] at h1
    exact h1
  rw [h, Nat.add_mul_div_left _ _ (by decide)]

private theorem pair_lt_tri_succ (x y : Nat) : pair x y < tri (x + y + 1) := by
  unfold pair
  rw [tri_succ]
  omega

private theorem tri_mono {a b : Nat} (h : a ≤ b) : tri a ≤ tri b := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step m _ ih =>
    rw [tri_succ]
    omega

private theorem tri_le_self_inv (n : Nat) : n ≤ tri n := by
  induction n with
  | zero => decide
  | succ k ih => rw [tri_succ]; omega

theorem pair_inj {x1 y1 x2 y2 : Nat} (h : pair x1 y1 = pair x2 y2) : x1 = x2 ∧ y1 = y2 := by
  have hsum : x1 + y1 = x2 + y2 := by
    rcases Nat.lt_trichotomy (x1 + y1) (x2 + y2) with hlt | heq | hgt
    · have h1 := pair_lt_tri_succ x1 y1
      have h2 : tri (x1 + y1 + 1) ≤ tri (x2 + y2) := tri_mono hlt
      have h3 : tri (x2 + y2) ≤ pair x2 y2 := Nat.le_add_right _ _
      omega
    · exact heq
    · have h1 := pair_lt_tri_succ x2 y2
      have h2 : tri (x2 + y2 + 1) ≤ tri (x1 + y1) := tri_mono hgt
      have h3 : tri (x1 + y1) ≤ pair x1 y1 := Nat.le_add_right _ _
      omega
  have hy : y1 = y2 := by
    unfold pair at h
    rw [hsum] at h
    omega
  omega

def unpairAux (z s : Nat) : Nat × Nat :=
  if h : z < tri (s + 1) then
    let y := z - tri s
    (s - y, y)
  else
    unpairAux z (s + 1)
termination_by z + 1 - s
decreasing_by
  have hle : tri (s + 1) ≤ z := Nat.le_of_not_lt h
  have htri2 := tri_le_self_inv (s + 1)
  omega

def unpair (z : Nat) : Nat × Nat := unpairAux z 0

private theorem unpairAux_pair (x y s : Nat) (hs : tri s ≤ pair x y) :
    unpairAux (pair x y) s = (x, y) := by
  unfold unpairAux
  by_cases hlt : pair x y < tri (s + 1)
  · simp only [hlt, ↓reduceDIte]
    have hs_le : s ≤ x + y := by
      rcases Nat.lt_or_ge (x + y) s with hgt | hle
      · have : tri (x + y + 1) ≤ tri s := tri_mono hgt
        have := pair_lt_tri_succ x y
        omega
      · exact hle
    have hxy_le : x + y ≤ s := by
      rcases Nat.lt_or_ge s (x + y) with hgt | hle
      · have : tri (s + 1) ≤ tri (x + y) := tri_mono hgt
        have : tri (x + y) ≤ pair x y := Nat.le_add_right _ _
        omega
      · exact hle
    have heq : s = x + y := Nat.le_antisymm hs_le hxy_le
    subst heq
    simp [pair]
  · simp only [hlt, ↓reduceDIte]
    exact unpairAux_pair x y (s + 1) (Nat.le_of_not_lt hlt)
termination_by (x + y + 1) - s
decreasing_by
  have hle : tri (s + 1) ≤ pair x y := Nat.le_of_not_lt hlt
  have hltp := pair_lt_tri_succ x y
  have hs1 : s + 1 ≤ x + y := by
    rcases Nat.lt_or_ge (x + y) (s + 1) with h2 | h1
    · have : tri (x + y + 1) ≤ tri (s + 1) := tri_mono h2
      omega
    · exact h1
  omega

theorem unpair_pair (x y : Nat) : unpair (pair x y) = (x, y) :=
  unpairAux_pair x y 0 (by simp [tri])

private theorem pair_unpair_aux (z s : Nat) (hs : tri s ≤ z) :
    pair (unpairAux z s).1 (unpairAux z s).2 = z := by
  unfold unpairAux
  by_cases hlt : z < tri (s + 1)
  · simp only [hlt, ↓reduceDIte]
    rw [tri_succ] at hlt
    simp only [pair]
    have h1 : s - (z - tri s) + (z - tri s) = s := by omega
    rw [h1]
    omega
  · simp only [hlt, ↓reduceDIte]
    exact pair_unpair_aux z (s + 1) (Nat.le_of_not_lt hlt)
termination_by z + 1 - s
decreasing_by
  have hle : tri (s + 1) ≤ z := Nat.le_of_not_lt hlt
  have htri2 := tri_le_self_inv (s + 1)
  omega

theorem pair_unpair (z : Nat) : pair (unpair z).1 (unpair z).2 = z :=
  pair_unpair_aux z 0 (by simp [tri])

/-! ## Section 2: Arithmetic Sequence P, q, D -/

def PSeq : Nat → Nat
  | 0 => 3
  | m + 1 => PSeq m * (2 * PSeq m + 1)

def qSeq (m : Nat) : Nat := 2 * PSeq m + 1

def DSeq (m : Nat) : Nat := PSeq m * (2 * PSeq m - 1)

theorem PSeq_ge_three (m : Nat) : 3 ≤ PSeq m := by
  induction m with
  | zero => decide
  | succ k ih =>
    unfold PSeq
    have h1 : 7 ≤ 2 * PSeq k + 1 := by omega
    have h3 : PSeq k * 1 ≤ PSeq k * (2 * PSeq k + 1) := Nat.mul_le_mul_left _ (by omega)
    omega

theorem qSeq_ge_seven (m : Nat) : 7 ≤ qSeq m := by
  unfold qSeq
  have := PSeq_ge_three m
  omega

theorem DSeq_ge_three (m : Nat) : 3 ≤ DSeq m := by
  unfold DSeq
  have hp := PSeq_ge_three m
  have h1 : 5 ≤ 2 * PSeq m - 1 := by omega
  have h3 : PSeq m * 1 ≤ PSeq m * (2 * PSeq m - 1) := Nat.mul_le_mul_left _ (by omega)
  omega

theorem DSeq_eq_mul_qSeq_add_one (m : Nat) :
    DSeq m = (PSeq m - 1) * qSeq m + 1 := by
  unfold DSeq qSeq
  have hp := PSeq_ge_three m
  obtain ⟨k, hk⟩ : ∃ k, PSeq m = k + 1 := ⟨PSeq m - 1, by omega⟩
  rw [hk]
  simp only [Nat.add_sub_cancel]
  have hsub : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  rw [hsub]
  have lhs : (k + 1) * (2 * k + 1) = k * (2 * k + 1) + (2 * k + 1) := Nat.succ_mul k (2 * k + 1)
  have h2k : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
  rw [lhs, h2k, Nat.mul_add k (2 * k + 1) 2, Nat.mul_comm k 2]
  omega

theorem DSeq_mod_qSeq (m : Nat) : DSeq m % qSeq m = 1 := by
  rw [DSeq_eq_mul_qSeq_add_one]
  have hq := qSeq_ge_seven m
  rw [Nat.mul_comm (PSeq m - 1) (qSeq m), Nat.mul_add_mod]
  exact Nat.mod_eq_of_lt (by omega)

theorem PSeq_dvd_of_le {n m : Nat} (h : n ≤ m) : PSeq n ∣ PSeq m := by
  induction h with
  | refl => exact Nat.dvd_refl _
  | @step k _ ih =>
    change PSeq n ∣ PSeq k * (2 * PSeq k + 1)
    exact Nat.dvd_trans ih (Nat.dvd_mul_right _ _)

theorem qSeq_dvd_PSeq_succ (n : Nat) : qSeq n ∣ PSeq (n + 1) := by
  unfold PSeq qSeq
  exact Nat.dvd_mul_left _ _

theorem qSeq_dvd_DSeq_of_lt {n m : Nat} (h : n < m) : qSeq n ∣ DSeq m := by
  have h1 : qSeq n ∣ PSeq (n + 1) := qSeq_dvd_PSeq_succ n
  have h2 : PSeq (n + 1) ∣ PSeq m := PSeq_dvd_of_le h
  have h3 : PSeq m ∣ DSeq m := by unfold DSeq; exact Nat.dvd_mul_right _ _
  exact Nat.dvd_trans h1 (Nat.dvd_trans h2 h3)

theorem PSeq_mono {n m : Nat} (h : n ≤ m) : PSeq n ≤ PSeq m := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step k _ ih =>
    change PSeq n ≤ PSeq k * (2 * PSeq k + 1)
    have hq : 1 ≤ 2 * PSeq k + 1 := by have := PSeq_ge_three k; omega
    have hmul : PSeq k ≤ PSeq k * (2 * PSeq k + 1) := by
      have h1 := Nat.mul_le_mul_left (PSeq k) hq
      rwa [Nat.mul_one] at h1
    exact Nat.le_trans ih hmul

theorem DSeq_lt_PSeq_succ (m : Nat) : DSeq m < PSeq (m + 1) := by
  unfold DSeq
  change PSeq m * (2 * PSeq m - 1) < PSeq m * (2 * PSeq m + 1)
  have hp := PSeq_ge_three m
  have h1 : 2 * PSeq m - 1 < 2 * PSeq m + 1 := by omega
  exact Nat.mul_lt_mul_of_pos_left h1 (Nat.lt_of_lt_of_le (by decide) hp)

theorem DSeq_add_three_lt_qSeq_of_lt {m n : Nat} (h : m < n) : DSeq m + 3 < qSeq n := by
  have h1 : DSeq m < PSeq (m + 1) := DSeq_lt_PSeq_succ m
  have h2 : PSeq (m + 1) ≤ PSeq n := PSeq_mono h
  have hp := PSeq_ge_three n
  unfold qSeq
  omega

/-! ## Section 3: Groups, Free Group Words, and Permutations -/

structure Grp (α : Type u) where
  one : α
  mul : α → α → α
  inv : α → α
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  one_mul : ∀ x, mul one x = x
  mul_one : ∀ x, mul x one = x
  mul_left_inv : ∀ x, mul (inv x) x = one

def gpow {α : Type u} (G : Grp α) (x : α) : Nat → α
  | 0 => G.one
  | n + 1 => G.mul (gpow G x n) x

theorem gpow_succ {α : Type u} (G : Grp α) (x : α) (n : Nat) :
    gpow G x (n + 1) = G.mul (gpow G x n) x := rfl

inductive Gen : Type
  | a | aInv | b | bInv
  deriving DecidableEq, Repr

def Gen.inv : Gen → Gen
  | .a => .aInv
  | .aInv => .a
  | .b => .bInv
  | .bInv => .b

abbrev Word := List Gen

def Word.inv (w : Word) : Word := (w.reverse).map Gen.inv

def Word.comm (u v : Word) : Word := Word.inv u ++ Word.inv v ++ u ++ v

def evalGen {α : Type u} (G : Grp α) (ga gb : α) : Gen → α
  | .a => ga
  | .aInv => G.inv ga
  | .b => gb
  | .bInv => G.inv gb

def evalWord {α : Type u} (G : Grp α) (ga gb : α) : Word → α
  | [] => G.one
  | g :: gs => G.mul (evalGen G ga gb g) (evalWord G ga gb gs)

theorem evalWord_append {α : Type u} (G : Grp α) (ga gb : α) (u v : Word) :
    evalWord G ga gb (u ++ v) = G.mul (evalWord G ga gb u) (evalWord G ga gb v) := by
  induction u with
  | nil =>
    simp [evalWord]
    exact (G.one_mul _).symm
  | cons g gs ih =>
    simp [evalWord, ih, G.mul_assoc]

theorem Grp.mul_right_inv {α : Type u} (G : Grp α) (x : α) : G.mul x (G.inv x) = G.one := by
  have h1 : G.mul (G.inv (G.inv x)) (G.mul (G.inv x) x) = G.mul (G.inv (G.inv x)) G.one := by
    rw [G.mul_left_inv]
  rw [← G.mul_assoc, G.mul_left_inv, G.one_mul, G.mul_one] at h1
  have h2 : G.mul (G.inv (G.inv x)) (G.inv x) = G.one := G.mul_left_inv (G.inv x)
  rw [← h1] at h2
  exact h2

theorem Grp.inv_mul {α : Type u} (G : Grp α) (x y : α) :
    G.inv (G.mul x y) = G.mul (G.inv y) (G.inv x) := by
  have h : G.mul (G.mul (G.inv y) (G.inv x)) (G.mul x y) = G.one := by
    rw [G.mul_assoc, ← G.mul_assoc (G.inv x) x y, G.mul_left_inv, G.one_mul, G.mul_left_inv]
  have h2 := congrArg (fun z => G.mul z (G.inv (G.mul x y))) h
  have h2' : G.mul (G.mul (G.mul (G.inv y) (G.inv x)) (G.mul x y)) (G.inv (G.mul x y)) =
      G.mul G.one (G.inv (G.mul x y)) := h2
  rw [G.mul_assoc, G.mul_right_inv, G.mul_one, G.one_mul] at h2'
  exact h2'.symm

theorem Grp.inv_inv {α : Type u} (G : Grp α) (x : α) : G.inv (G.inv x) = x := by
  have h := G.mul_left_inv (G.inv x)
  have h2 := congrArg (fun z => G.mul z x) h
  have h2' : G.mul (G.mul (G.inv (G.inv x)) (G.inv x)) x = G.mul G.one x := h2
  rw [G.mul_assoc, G.mul_left_inv, G.mul_one, G.one_mul] at h2'
  exact h2'

theorem Grp.inv_one {α : Type u} (G : Grp α) : G.inv G.one = G.one := by
  have h := G.mul_left_inv G.one
  rw [G.mul_one] at h
  exact h

theorem evalWord_inv {α : Type u} (G : Grp α) (ga gb : α) (w : Word) :
    evalWord G ga gb (Word.inv w) = G.inv (evalWord G ga gb w) := by
  induction w with
  | nil =>
    simp [Word.inv, evalWord, G.inv_one]
  | cons g gs ih =>
    unfold Word.inv at ih ⊢
    rw [List.reverse_cons, List.map_append, List.map_singleton]
    rw [evalWord_append, ih]
    simp only [evalWord, G.mul_one]
    have hg : evalGen G ga gb g.inv = G.inv (evalGen G ga gb g) := by
      cases g <;> simp [Gen.inv, evalGen, G.inv_inv]
    rw [hg, G.inv_mul]

private theorem mul_gpow_eq_gpow_mul {α : Type u} (G : Grp α) (ga : α) (n : Nat) :
    G.mul ga (gpow G ga n) = G.mul (gpow G ga n) ga := by
  induction n with
  | zero => simp [gpow, G.mul_one, G.one_mul]
  | succ j ih =>
    rw [gpow_succ, ← G.mul_assoc, ih, G.mul_assoc]

theorem evalWord_replicate_a {α : Type u} (G : Grp α) (ga gb : α) (n : Nat) :
    evalWord G ga gb (List.replicate n Gen.a) = gpow G ga n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ]
    simp only [evalWord, evalGen]
    rw [ih, gpow_succ, mul_gpow_eq_gpow_mul]

theorem evalWord_replicate_aInv {α : Type u} (G : Grp α) (ga gb : α) (n : Nat) :
    evalWord G ga gb (List.replicate n Gen.aInv) = G.inv (gpow G ga n) := by
  have h1 : Word.inv (List.replicate n Gen.a) = List.replicate n Gen.aInv := by
    unfold Word.inv
    rw [List.reverse_replicate, List.map_replicate]
    rfl
  rw [← h1, evalWord_inv, evalWord_replicate_a]

def wWord (m : Nat) : Word :=
  let D := DSeq m
  let conj := List.replicate D Gen.aInv ++ [Gen.b] ++ List.replicate D Gen.a
  Word.comm [Gen.b] conj

theorem evalWord_wWord {α : Type u} (G : Grp α) (ga gb : α) (m : Nat) :
    evalWord G ga gb (wWord m) =
      let aD := gpow G ga (DSeq m)
      let c := G.mul (G.inv aD) (G.mul gb aD)
      G.mul (G.inv gb) (G.mul (G.inv c) (G.mul gb c)) := by
  unfold wWord Word.comm
  simp only [evalWord_append, evalWord_inv, evalWord, evalGen, G.mul_one]
  rw [evalWord_replicate_aInv, evalWord_replicate_a]
  simp only [G.mul_assoc]

/-! ## Section 4: Symmetric Groups Perm q -/

structure Perm (q : Nat) where
  f : Fin q → Fin q
  inv : Fin q → Fin q
  left_inv : ∀ x, inv (f x) = x
  right_inv : ∀ x, f (inv x) = x

theorem Perm.ext {q : Nat} {p1 p2 : Perm q} (h : ∀ x, p1.f x = p2.f x) : p1 = p2 := by
  cases p1 with
  | mk f1 i1 l1 r1 =>
    cases p2 with
    | mk f2 i2 l2 r2 =>
      have hf : f1 = f2 := funext h
      subst hf
      have hi : i1 = i2 := funext fun x => by
        have := l1 (i2 x)
        rw [r2 x] at this
        exact this
      subst hi
      rfl

def Perm.one (q : Nat) : Perm q where
  f := id
  inv := id
  left_inv _ := rfl
  right_inv _ := rfl

def Perm.mul {q : Nat} (p1 p2 : Perm q) : Perm q where
  f x := p1.f (p2.f x)
  inv x := p2.inv (p1.inv x)
  left_inv x := by simp [p1.left_inv, p2.left_inv]
  right_inv x := by simp [p1.right_inv, p2.right_inv]

def Perm.invPerm {q : Nat} (p : Perm q) : Perm q where
  f := p.inv
  inv := p.f
  left_inv := p.right_inv
  right_inv := p.left_inv

def PermGrp (q : Nat) : Grp (Perm q) where
  one := Perm.one q
  mul := Perm.mul
  inv := Perm.invPerm
  mul_assoc x y z := Perm.ext fun _ => rfl
  one_mul x := Perm.ext fun _ => rfl
  mul_one x := Perm.ext fun _ => rfl
  mul_left_inv x := Perm.ext fun i => x.left_inv i

def finAll (q : Nat) (P : Fin q → Bool) : Bool :=
  go q (Nat.le_refl q)
where
  go : (k : Nat) → k ≤ q → Bool
    | 0, _ => true
    | k + 1, hk => P ⟨k, hk⟩ && go k (Nat.le_of_lt hk)

theorem finAll_eq_true {q : Nat} {P : Fin q → Bool} :
    finAll q P = true ↔ ∀ i : Fin q, P i = true := by
  unfold finAll
  suffices h : ∀ k (hk : k ≤ q), finAll.go q P k hk = true ↔ ∀ i : Fin q, i.val < k → P i = true by
    constructor
    · intro h1 i
      exact (h q (Nat.le_refl q)).mp h1 i i.isLt
    · intro h1
      exact (h q (Nat.le_refl q)).mpr fun i _ => h1 i
  intro k hk
  induction k with
  | zero =>
    simp [finAll.go]
  | succ k ih =>
    simp only [finAll.go, Bool.and_eq_true]
    constructor
    · rintro ⟨hk1, hrest⟩ i hi
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | heq
      · exact (ih (Nat.le_of_lt hk)).mp hrest i hlt
      · have : i = ⟨k, hk⟩ := Fin.ext heq
        rw [this]
        exact hk1
    · intro hall
      refine ⟨hall ⟨k, hk⟩ (Nat.lt_succ_self k), (ih (Nat.le_of_lt hk)).mpr ?_⟩
      intro i hi
      exact hall i (Nat.lt_succ_of_lt hi)

def Perm.beq {q : Nat} (p1 p2 : Perm q) : Bool :=
  finAll q fun i => decide (p1.f i = p2.f i)

theorem Perm.beq_eq_true {q : Nat} {p1 p2 : Perm q} :
    Perm.beq p1 p2 = true ↔ p1 = p2 := by
  unfold Perm.beq
  rw [finAll_eq_true]
  constructor
  · intro h
    exact Perm.ext fun i => of_decide_eq_true (h i)
  · intro h i
    subst h
    exact decide_eq_true rfl

instance (q : Nat) : DecidableEq (Perm q) := fun p1 p2 =>
  if h : Perm.beq p1 p2 = true then
    isTrue (Perm.beq_eq_true.mp h)
  else
    isFalse fun heq => h (Perm.beq_eq_true.mpr heq)

/-! ## Section 5: Generators and Separation Theorem -/

private theorem shift_cancel_left (q x k : Nat) (hq : 0 < q) (hx : x < q) :
    ((x + k) % q + (q - k % q)) % q = x := by
  have hk : k % q < q := Nat.mod_lt _ hq
  have hkm : k % q ≤ k := Nat.mod_le k q
  have hstep : ((x + k) % q + (q - k % q)) % q = ((x + k) + (q - k % q)) % q := by
    rw [Nat.add_mod ((x + k) % q) (q - k % q) q, Nat.mod_mod, ← Nat.add_mod]
  rw [hstep]
  have hdiv : q ∣ (k - k % q) := ⟨k / q, by have := Nat.div_add_mod k q; omega⟩
  rcases hdiv with ⟨t, ht⟩
  have heq : x + k + (q - k % q) = x + q * (t + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    omega
  rw [heq, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt hx

private theorem shift_cancel_right (q x k : Nat) (hq : 0 < q) (hx : x < q) :
    ((x + (q - k % q)) % q + k) % q = x := by
  have hk : k % q < q := Nat.mod_lt _ hq
  have hkm : k % q ≤ k := Nat.mod_le k q
  have hstep : ((x + (q - k % q)) % q + k) % q = (x + (q - k % q) + k) % q := by
    rw [Nat.add_mod ((x + (q - k % q)) % q) k q, Nat.mod_mod, ← Nat.add_mod]
  rw [hstep]
  have hdiv : q ∣ (k - k % q) := ⟨k / q, by have := Nat.div_add_mod k q; omega⟩
  rcases hdiv with ⟨t, ht⟩
  have heq : x + (q - k % q) + k = x + q * (t + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    omega
  rw [heq, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt hx

def shiftPerm (q k : Nat) (hq : 0 < q) : Perm q where
  f x := ⟨(x.val + k) % q, Nat.mod_lt _ hq⟩
  inv x := ⟨(x.val + (q - k % q)) % q, Nat.mod_lt _ hq⟩
  left_inv x := Fin.ext (shift_cancel_left q x.val k hq x.isLt)
  right_inv x := Fin.ext (shift_cancel_right q x.val k hq x.isLt)

def aPerm (q : Nat) (hq : 0 < q) : Perm q := shiftPerm q 1 hq

theorem gpow_aPerm (q : Nat) (hq : 0 < q) (k : Nat) :
    gpow (PermGrp q) (aPerm q hq) k = shiftPerm q k hq := by
  induction k with
  | zero =>
    apply Perm.ext
    intro x
    apply Fin.ext
    simp [gpow, PermGrp, Perm.one, shiftPerm]
    exact (Nat.mod_eq_of_lt x.isLt).symm
  | succ k ih =>
    rw [gpow_succ, ih]
    apply Perm.ext
    intro x
    apply Fin.ext
    simp only [PermGrp, Perm.mul, aPerm, shiftPerm]
    change (((x.val + 1) % q) + k) % q = (x.val + (k + 1)) % q
    rw [Nat.add_mod ((x.val + 1) % q) k q, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc, Nat.add_comm 1 k]

def bPerm (q : Nat) (hq : 3 ≤ q) : Perm q where
  f x :=
    if x.val = 0 then ⟨1, by omega⟩
    else if x.val = 1 then ⟨2, by omega⟩
    else if x.val = 2 then ⟨0, by omega⟩
    else x
  inv x :=
    if x.val = 0 then ⟨2, by omega⟩
    else if x.val = 1 then ⟨0, by omega⟩
    else if x.val = 2 then ⟨1, by omega⟩
    else x
  left_inv x := by
    apply Fin.ext
    by_cases h0 : x.val = 0
    · simp [h0]
    · by_cases h1 : x.val = 1
      · simp [h1]
      · by_cases h2 : x.val = 2
        · simp [h2]
        · simp [h0, h1, h2]
  right_inv x := by
    apply Fin.ext
    by_cases h0 : x.val = 0
    · simp [h0]
    · by_cases h1 : x.val = 1
      · simp [h1]
      · by_cases h2 : x.val = 2
        · simp [h2]
        · simp [h0, h1, h2]

theorem eval_wWord_lt {n m : Nat} (h : n < m) :
    let q := qSeq n
    have hq7 : 7 ≤ q := qSeq_ge_seven n
    evalWord (PermGrp q) (aPerm q (by omega)) (bPerm q (by omega)) (wWord m) = Perm.one q := by
  intro q hq7
  rw [evalWord_wWord, gpow_aPerm]
  have hdvd : q ∣ DSeq m := qSeq_dvd_DSeq_of_lt h
  have hshift : shiftPerm q (DSeq m) (by omega) = Perm.one q := by
    apply Perm.ext
    intro x
    apply Fin.ext
    rcases hdvd with ⟨t, ht⟩
    simp [shiftPerm, Perm.one, ht, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt x.isLt
  have h1 : Perm.one q = (PermGrp q).one := rfl
  rw [hshift, h1]
  dsimp only
  rw [(PermGrp q).inv_one, (PermGrp q).one_mul, (PermGrp q).mul_one]
  rw [← (PermGrp q).mul_assoc ((PermGrp q).inv _) (bPerm q _) (bPerm q _),
      (PermGrp q).mul_left_inv, (PermGrp q).one_mul, (PermGrp q).mul_left_inv]

theorem eval_wWord_eq (m : Nat) :
    let q := qSeq m
    have hq7 : 7 ≤ q := qSeq_ge_seven m
    evalWord (PermGrp q) (aPerm q (by omega)) (bPerm q (by omega)) (wWord m) ≠ Perm.one q := by
  intro q hq7 heq
  rw [evalWord_wWord, gpow_aPerm] at heq
  have hmod : DSeq m % q = 1 := DSeq_mod_qSeq m
  have hshift : shiftPerm q (DSeq m) (by omega) = aPerm q (by omega) := by
    apply Perm.ext
    intro x
    apply Fin.ext
    simp only [shiftPerm, aPerm]
    rw [Nat.add_mod x.val (DSeq m) q, hmod, Nat.add_mod x.val 1 q, Nat.mod_eq_of_lt (by omega : 1 < q)]
  rw [hshift] at heq
  let a := aPerm q (by omega)
  let b := bPerm q (by omega)
  let c := (PermGrp q).mul ((PermGrp q).inv a) ((PermGrp q).mul b a)
  have hcb_eval : c.f ⟨2, by omega⟩ = ⟨2, by omega⟩ := by
    apply Fin.ext
    change ((b.f ⟨(2 + 1) % q, _⟩).val + (q - 1 % q)) % q = 2
    have h2 : (2 + 1) % q = 3 := Nat.mod_eq_of_lt (by omega)
    have hbf3 : (b.f ⟨3, by omega⟩).val = 3 := by simp [b, bPerm]
    have hbf_eq : (b.f ⟨(2 + 1) % q, Nat.mod_lt _ (by omega)⟩).val = 3 := by
      have hfin : (⟨(2 + 1) % q, Nat.mod_lt _ (by omega)⟩ : Fin q) = ⟨3, by omega⟩ := Fin.ext h2
      rw [hfin, hbf3]
    rw [hbf_eq]
    have hmod1 : 1 % q = 1 := Nat.mod_eq_of_lt (by omega)
    rw [hmod1]
    have h3 : 3 + (q - 1) = 2 + q := by omega
    rw [h3, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by omega)
  have hc_qm1 : c.f ⟨q - 1, by omega⟩ = ⟨0, by omega⟩ := by
    apply Fin.ext
    change ((b.f ⟨((q - 1) + 1) % q, _⟩).val + (q - 1 % q)) % q = 0
    have hq1 : ((q - 1) + 1) % q = 0 := by
      have : (q - 1) + 1 = q := by omega
      rw [this, Nat.mod_self]
    have hbf0 : (b.f ⟨0, by omega⟩).val = 1 := by simp [b, bPerm]
    have hbf_eq : (b.f ⟨((q - 1) + 1) % q, Nat.mod_lt _ (by omega)⟩).val = 1 := by
      have hfin : (⟨((q - 1) + 1) % q, Nat.mod_lt _ (by omega)⟩ : Fin q) = ⟨0, by omega⟩ := Fin.ext hq1
      rw [hfin, hbf0]
    rw [hbf_eq]
    have hmod1 : 1 % q = 1 := Nat.mod_eq_of_lt (by omega)
    rw [hmod1]
    have : 1 + (q - 1) = q := by omega
    rw [this, Nat.mod_self]
  have hcinv0 : c.inv ⟨0, by omega⟩ = ⟨q - 1, by omega⟩ := by
    rw [← hc_qm1]
    exact c.left_inv ⟨q - 1, by omega⟩
  have hb2 : b.f ⟨2, by omega⟩ = ⟨0, by omega⟩ := by
    apply Fin.ext; simp [b, bPerm]
  have hbinv_qm1 : b.inv ⟨q - 1, by omega⟩ = ⟨q - 1, by omega⟩ := by
    apply Fin.ext
    simp only [b, bPerm]
    have hne0 : ¬(q - 1 = 0) := by omega
    have hne1 : ¬(q - 1 = 1) := by omega
    have hne2 : ¬(q - 1 = 2) := by omega
    simp [hne0, hne1, hne2]
  have hval := congrArg (fun p => (p.f ⟨2, by omega⟩).val) heq
  change (b.inv (c.inv (b.f (c.f ⟨2, by omega⟩)))).val = 2 at hval
  rw [hcb_eval, hb2, hcinv0, hbinv_qm1] at hval
  dsimp only at hval
  omega

theorem eval_wWord_gt {n m : Nat} (h : m < n) :
    let q := qSeq n
    have hq7 : 7 ≤ q := qSeq_ge_seven n
    evalWord (PermGrp q) (aPerm q (by omega)) (bPerm q (by omega)) (wWord m) = Perm.one q := by
  intro q hq7
  rw [evalWord_wWord, gpow_aPerm]
  let aD := shiftPerm q (DSeq m) (by omega)
  let b := bPerm q (by omega)
  let c := (PermGrp q).mul ((PermGrp q).inv aD) ((PermGrp q).mul b aD)
  have hD3 : 3 ≤ DSeq m := DSeq_ge_three m
  have hDq : DSeq m + 3 < q := DSeq_add_three_lt_qSeq_of_lt h
  have hc_fix : ∀ x : Fin q, x.val < 3 → c.f x = x := by
    intro x hx
    have hxD : x.val + DSeq m < q := by omega
    have hmod : (x.val + DSeq m) % q = x.val + DSeq m := Nat.mod_eq_of_lt hxD
    have hbf : b.f (aD.f x) = aD.f x := by
      apply Fin.ext
      change (b.f ⟨(x.val + DSeq m) % q, Nat.mod_lt _ (by omega)⟩).val = (x.val + DSeq m) % q
      have hfin : (⟨(x.val + DSeq m) % q, Nat.mod_lt _ (by omega)⟩ : Fin q) = ⟨x.val + DSeq m, hxD⟩ :=
        Fin.ext hmod
      rw [hfin, hmod]
      simp only [b, bPerm]
      split
      · omega
      · split
        · omega
        · split
          · omega
          · rfl
    change aD.inv (b.f (aD.f x)) = x
    rw [hbf, aD.left_inv]
  have hcinv_fix : ∀ x : Fin q, x.val < 3 → c.inv x = x := by
    intro x hx
    exact (congrArg c.inv (hc_fix x hx)).symm.trans (c.left_inv x)
  have hb_lt3 : ∀ x : Fin q, x.val < 3 → (b.f x).val < 3 := by
    intro x hx
    simp only [b, bPerm]
    by_cases h0 : x.val = 0
    · simp [h0]
    · by_cases h1 : x.val = 1
      · simp [h1]
      · by_cases h2 : x.val = 2
        · simp [h2]
        · simp [h0, h1, h2]; exact hx
  have hc_ge3 : ∀ x : Fin q, 3 ≤ x.val → 3 ≤ (c.f x).val := by
    intro x hx
    rcases Nat.lt_or_ge (c.f x).val 3 with hlt | hge
    · have h1 := hc_fix (c.f x) hlt
      have h2 : x = c.f x := by
        calc x = c.inv (c.f x) := (c.left_inv x).symm
          _ = c.inv (c.f (c.f x)) := congrArg c.inv h1.symm
          _ = c.f x := c.left_inv (c.f x)
      have h3 := congrArg Fin.val h2
      omega
    · exact hge
  apply Perm.ext
  intro x
  change b.inv (c.inv (b.f (c.f x))) = x
  rcases Nat.lt_or_ge x.val 3 with hxlt | hxge
  · rw [hc_fix x hxlt, hcinv_fix (b.f x) (hb_lt3 x hxlt), b.left_inv]
  · have hcf_ge3 : 3 ≤ (c.f x).val := hc_ge3 x hxge
    have hbcf : b.f (c.f x) = c.f x := by
      apply Fin.ext
      simp only [b, bPerm]
      split
      · omega
      · split
        · omega
        · split
          · omega
          · rfl
    rw [hbcf, c.left_inv]
    apply Fin.ext
    simp only [b, bPerm]
    split
    · omega
    · split
      · omega
      · split
        · omega
        · rfl

/-! ## Section 6: Kleene μ-Recursive Functions and Undecidability of Halting -/

inductive Code : Type
  | zero : Code
  | succ : Code
  | fst : Code
  | snd : Code
  | pairCode : Code → Code → Code
  | comp : Code → Code → Code
  | prec : Code → Code → Code
  | mu : Code → Code
  deriving DecidableEq, Repr

mutual
  def evalFuel : Nat → Code → Nat → Option Nat
    | 0, _, _ => none
    | fuel + 1, .zero, _ => some 0
    | fuel + 1, .succ, x => some (x + 1)
    | fuel + 1, .fst, x => some (unpair x).1
    | fuel + 1, .snd, x => some (unpair x).2
    | fuel + 1, .pairCode f g, x =>
      match evalFuel fuel f x, evalFuel fuel g x with
      | some a, some b => some (pair a b)
      | _, _ => none
    | fuel + 1, .comp f g, x =>
      match evalFuel fuel g x with
      | some y => evalFuel fuel f y
      | none => none
    | fuel + 1, .prec g h, x =>
      let p := unpair x
      precLoop fuel g h p.1 p.2
    | fuel + 1, .mu f, x =>
      muLoop fuel f x 0 fuel

  def precLoop (fuel : Nat) (g h : Code) (a : Nat) : Nat → Option Nat
    | 0 => evalFuel fuel g a
    | k + 1 =>
      match precLoop fuel g h a k with
      | some r => evalFuel fuel h (pair a (pair k r))
      | none => none

  def muLoop (fuel : Nat) (f : Code) (x y : Nat) : Nat → Option Nat
    | 0 => none
    | rem + 1 =>
      match evalFuel fuel f (pair x y) with
      | some 0 => some y
      | some (_ + 1) => muLoop fuel f x (y + 1) rem
      | none => none
end

private theorem precLoop_mono
    (ih : ∀ {c x v fuel2}, fuel1 ≤ fuel2 → evalFuel fuel1 c x = some v → evalFuel fuel2 c x = some v)
    {g h : Code} {a k v fuel2 : Nat} (hle : fuel1 ≤ fuel2)
    (heq : precLoop fuel1 g h a k = some v) :
    precLoop fuel2 g h a k = some v := by
  induction k generalizing v with
  | zero =>
    simp only [precLoop] at heq ⊢
    exact ih hle heq
  | succ k ihk =>
    simp only [precLoop] at heq ⊢
    cases hp : precLoop fuel1 g h a k with
    | none => rw [hp] at heq; contradiction
    | some r =>
      rw [hp] at heq
      rw [ihk hp]
      exact ih hle heq

private theorem muLoop_mono
    (ih : ∀ {c x v fuel2}, fuel1 ≤ fuel2 → evalFuel fuel1 c x = some v → evalFuel fuel2 c x = some v)
    {f : Code} {x y rem1 rem2 v fuel2 : Nat} (hf : fuel1 ≤ fuel2) (hrem : rem1 ≤ rem2)
    (heq : muLoop fuel1 f x y rem1 = some v) :
    muLoop fuel2 f x y rem2 = some v := by
  induction rem1 generalizing y rem2 with
  | zero => simp [muLoop] at heq
  | succ r1 ihr =>
    cases rem2 with
    | zero => omega
    | succ r2 =>
      simp only [muLoop] at heq ⊢
      cases hev : evalFuel fuel1 f (pair x y) with
      | none => rw [hev] at heq; contradiction
      | some val =>
        rw [hev] at heq
        rw [ih hf hev]
        cases val with
        | zero => exact heq
        | succ _ => exact ihr (by omega) heq

theorem evalFuel_mono {fuel1 fuel2 : Nat} {c : Code} {x v : Nat}
    (hle : fuel1 ≤ fuel2) (heq : evalFuel fuel1 c x = some v) :
    evalFuel fuel2 c x = some v := by
  induction fuel1 generalizing fuel2 c x v with
  | zero => simp [evalFuel] at heq
  | succ f1 ih =>
    cases fuel2 with
    | zero => omega
    | succ f2 =>
      have hf : f1 ≤ f2 := by omega
      cases c with
      | zero => simp only [evalFuel] at heq ⊢; exact heq
      | succ => simp only [evalFuel] at heq ⊢; exact heq
      | fst => simp only [evalFuel] at heq ⊢; exact heq
      | snd => simp only [evalFuel] at heq ⊢; exact heq
      | pairCode c1 c2 =>
        simp only [evalFuel] at heq ⊢
        cases h1 : evalFuel f1 c1 x with
        | none => rw [h1] at heq; contradiction
        | some a =>
          cases h2 : evalFuel f1 c2 x with
          | none => rw [h1, h2] at heq; contradiction
          | some b =>
            rw [h1, h2] at heq
            rw [ih hf h1, ih hf h2]
            exact heq
      | comp c1 c2 =>
        simp only [evalFuel] at heq ⊢
        cases h2 : evalFuel f1 c2 x with
        | none => rw [h2] at heq; contradiction
        | some y =>
          rw [h2] at heq
          rw [ih hf h2]
          exact ih hf heq
      | prec g h =>
        simp only [evalFuel] at heq ⊢
        exact precLoop_mono (fun hle' heq' => ih hle' heq') hf heq
      | mu f =>
        simp only [evalFuel] at heq ⊢
        exact muLoop_mono (fun hle' heq' => ih hle' heq') hf hf heq

def Computes (c : Code) (x y : Nat) : Prop :=
  ∃ fuel, evalFuel fuel c x = some y

def Halts (c : Code) (x : Nat) : Prop :=
  ∃ y, Computes c x y

def Total (c : Code) : Prop :=
  ∀ x, Halts c x

theorem computes_unique {c : Code} {x y1 y2 : Nat}
    (h1 : Computes c x y1) (h2 : Computes c x y2) : y1 = y2 := by
  rcases h1 with ⟨f1, hf1⟩
  rcases h2 with ⟨f2, hf2⟩
  rcases Nat.le_or_ge f1 f2 with hle | hge
  · have h1' := evalFuel_mono hle hf1
    rw [h1'] at hf2
    cases hf2
    rfl
  · have h2' := evalFuel_mono hge hf2
    rw [h2'] at hf1
    cases hf1
    rfl

def encodeCode : Code → Nat
  | .zero => 0
  | .succ => 1
  | .fst => 2
  | .snd => 3
  | .pairCode a b => 4 + 4 * pair (encodeCode a) (encodeCode b)
  | .comp a b => 5 + 4 * pair (encodeCode a) (encodeCode b)
  | .prec a b => 6 + 4 * pair (encodeCode a) (encodeCode b)
  | .mu a => 7 + 4 * encodeCode a

private theorem pair_fst_le (x y : Nat) : x ≤ pair x y := by
  have h1 : x ≤ x + y := Nat.le_add_right x y
  have h2 : x + y ≤ tri (x + y) := tri_le_self_inv (x + y)
  unfold pair
  omega

private theorem pair_snd_le (x y : Nat) : y ≤ pair x y := by
  unfold pair
  omega

def decodeCode (n : Nat) : Code :=
  if h0 : n = 0 then .zero
  else if h1 : n = 1 then .succ
  else if h2 : n = 2 then .fst
  else if h3 : n = 3 then .snd
  else
    let q := (n - 4) / 4
    let r := (n - 4) % 4
    have hq_le : 4 * q ≤ n - 4 := Nat.mul_div_le (n - 4) 4
    if hr0 : r = 0 then
      let p := unpair q
      have _h1 : p.1 < n := by
        have := pair_fst_le p.1 p.2
        have hpu : pair p.1 p.2 = q := pair_unpair q
        omega
      have _h2 : p.2 < n := by
        have := pair_snd_le p.1 p.2
        have hpu : pair p.1 p.2 = q := pair_unpair q
        omega
      .pairCode (decodeCode p.1) (decodeCode p.2)
    else if hr1 : r = 1 then
      let p := unpair q
      have _h1 : p.1 < n := by
        have := pair_fst_le p.1 p.2
        have hpu : pair p.1 p.2 = q := pair_unpair q
        omega
      have _h2 : p.2 < n := by
        have := pair_snd_le p.1 p.2
        have hpu : pair p.1 p.2 = q := pair_unpair q
        omega
      .comp (decodeCode p.1) (decodeCode p.2)
    else if hr2 : r = 2 then
      let p := unpair q
      have _h1 : p.1 < n := by
        have := pair_fst_le p.1 p.2
        have hpu : pair p.1 p.2 = q := pair_unpair q
        omega
      have _h2 : p.2 < n := by
        have := pair_snd_le p.1 p.2
        have hpu : pair p.1 p.2 = q := pair_unpair q
        omega
      .prec (decodeCode p.1) (decodeCode p.2)
    else
      have _hq : q < n := by omega
      .mu (decodeCode q)
termination_by n
decreasing_by
  all_goals assumption

theorem decodeCode_encodeCode (c : Code) : decodeCode (encodeCode c) = c := by
  induction c with
  | zero => simp [encodeCode, decodeCode]
  | succ => simp [encodeCode, decodeCode]
  | fst => simp [encodeCode, decodeCode]
  | snd => simp [encodeCode, decodeCode]
  | pairCode a b iha ihb =>
    unfold encodeCode
    rw [decodeCode]
    have h0 : ¬(4 + 4 * pair (encodeCode a) (encodeCode b) = 0) := by omega
    have h1 : ¬(4 + 4 * pair (encodeCode a) (encodeCode b) = 1) := by omega
    have h2 : ¬(4 + 4 * pair (encodeCode a) (encodeCode b) = 2) := by omega
    have h3 : ¬(4 + 4 * pair (encodeCode a) (encodeCode b) = 3) := by omega
    simp only [h0, h1, h2, h3, ↓reduceDIte]
    have hq : (4 + 4 * pair (encodeCode a) (encodeCode b) - 4) / 4 = pair (encodeCode a) (encodeCode b) := by
      have : 4 + 4 * pair (encodeCode a) (encodeCode b) - 4 = 4 * pair (encodeCode a) (encodeCode b) := by omega
      rw [this, Nat.mul_div_right _ (by decide)]
    have hr : (4 + 4 * pair (encodeCode a) (encodeCode b) - 4) % 4 = 0 := by
      have : 4 + 4 * pair (encodeCode a) (encodeCode b) - 4 = 4 * pair (encodeCode a) (encodeCode b) := by omega
      rw [this, Nat.mul_mod_right]
    simp only [hr, ↓reduceDIte, hq, unpair_pair, iha, ihb]
  | comp a b iha ihb =>
    unfold encodeCode
    rw [decodeCode]
    have h0 : ¬(5 + 4 * pair (encodeCode a) (encodeCode b) = 0) := by omega
    have h1 : ¬(5 + 4 * pair (encodeCode a) (encodeCode b) = 1) := by omega
    have h2 : ¬(5 + 4 * pair (encodeCode a) (encodeCode b) = 2) := by omega
    have h3 : ¬(5 + 4 * pair (encodeCode a) (encodeCode b) = 3) := by omega
    simp only [h0, h1, h2, h3, ↓reduceDIte]
    have hsub : 5 + 4 * pair (encodeCode a) (encodeCode b) - 4 = 1 + 4 * pair (encodeCode a) (encodeCode b) := by omega
    have hq : (5 + 4 * pair (encodeCode a) (encodeCode b) - 4) / 4 = pair (encodeCode a) (encodeCode b) := by
      rw [hsub, Nat.add_mul_div_left _ _ (by decide)]
      simp
    have hr : (5 + 4 * pair (encodeCode a) (encodeCode b) - 4) % 4 = 1 := by
      rw [hsub, Nat.add_mul_mod_self_left]
    have hr0 : ¬((5 + 4 * pair (encodeCode a) (encodeCode b) - 4) % 4 = 0) := by rw [hr]; decide
    simp only [hr, ↓reduceDIte, hq, unpair_pair, iha, ihb]
    simp
  | prec a b iha ihb =>
    unfold encodeCode
    rw [decodeCode]
    have h0 : ¬(6 + 4 * pair (encodeCode a) (encodeCode b) = 0) := by omega
    have h1 : ¬(6 + 4 * pair (encodeCode a) (encodeCode b) = 1) := by omega
    have h2 : ¬(6 + 4 * pair (encodeCode a) (encodeCode b) = 2) := by omega
    have h3 : ¬(6 + 4 * pair (encodeCode a) (encodeCode b) = 3) := by omega
    simp only [h0, h1, h2, h3, ↓reduceDIte]
    have hsub : 6 + 4 * pair (encodeCode a) (encodeCode b) - 4 = 2 + 4 * pair (encodeCode a) (encodeCode b) := by omega
    have hq : (6 + 4 * pair (encodeCode a) (encodeCode b) - 4) / 4 = pair (encodeCode a) (encodeCode b) := by
      rw [hsub, Nat.add_mul_div_left _ _ (by decide)]
      simp
    have hr : (6 + 4 * pair (encodeCode a) (encodeCode b) - 4) % 4 = 2 := by
      rw [hsub, Nat.add_mul_mod_self_left]
    have hr0 : ¬((6 + 4 * pair (encodeCode a) (encodeCode b) - 4) % 4 = 0) := by rw [hr]; decide
    have hr1 : ¬((6 + 4 * pair (encodeCode a) (encodeCode b) - 4) % 4 = 1) := by rw [hr]; decide
    simp only [hr, ↓reduceDIte, hq, unpair_pair, iha, ihb]
    simp
  | mu a iha =>
    unfold encodeCode
    rw [decodeCode]
    have h0 : ¬(7 + 4 * encodeCode a = 0) := by omega
    have h1 : ¬(7 + 4 * encodeCode a = 1) := by omega
    have h2 : ¬(7 + 4 * encodeCode a = 2) := by omega
    have h3 : ¬(7 + 4 * encodeCode a = 3) := by omega
    simp only [h0, h1, h2, h3, ↓reduceDIte]
    have hsub : 7 + 4 * encodeCode a - 4 = 3 + 4 * encodeCode a := by omega
    have hq : (7 + 4 * encodeCode a - 4) / 4 = encodeCode a := by
      rw [hsub, Nat.add_mul_div_left _ _ (by decide)]
      simp
    have hr : (7 + 4 * encodeCode a - 4) % 4 = 3 := by
      rw [hsub, Nat.add_mul_mod_self_left]
    have hr0 : ¬((7 + 4 * encodeCode a - 4) % 4 = 0) := by rw [hr]; decide
    have hr1 : ¬((7 + 4 * encodeCode a - 4) % 4 = 1) := by rw [hr]; decide
    have hr2 : ¬((7 + 4 * encodeCode a - 4) % 4 = 2) := by rw [hr]; decide
    simp only [hr0, hr1, hr2, ↓reduceDIte, hq, iha]

def Decides (c : Code) (P : Nat → Prop) : Prop :=
  ∀ x, (Computes c x 1 ∧ P x) ∨ (Computes c x 0 ∧ ¬ P x)

def HaltDiag (e : Nat) : Prop :=
  Halts (decodeCode e) e

private theorem muLoop_nonzero_none {fuel : Nat} {f : Code} {x y rem : Nat}
    (h : ∀ z, ∃ fuel', evalFuel fuel' f (pair x z) = some 1) :
    muLoop fuel f x y rem = none := by
  induction rem generalizing y with
  | zero => simp [muLoop]
  | succ r ih =>
    simp only [muLoop]
    cases hev : evalFuel fuel f (pair x y) with
    | none => rfl
    | some val =>
      cases val with
      | zero =>
        rcases h y with ⟨fuel', hf'⟩
        have hEq := computes_unique ⟨fuel, hev⟩ ⟨fuel', hf'⟩
        omega
      | succ _ => exact ih

theorem haltDiag_undecidable : ¬ ∃ dec : Code, Decides dec HaltDiag := by
  rintro ⟨dec, hdec⟩
  let diag : Code := Code.mu (Code.comp dec Code.fst)
  let e0 : Nat := encodeCode diag
  rcases hdec e0 with ⟨hcomp1, hhalt⟩ | ⟨hcomp0, hnhalt⟩
  · have hdiag_halt : Halts diag e0 := by
      unfold HaltDiag at hhalt
      rwa [decodeCode_encodeCode] at hhalt
    rcases hdiag_halt with ⟨y, fuel, hfuel⟩
    cases fuel with
    | zero => simp [evalFuel] at hfuel
    | succ f =>
      simp only [diag, evalFuel] at hfuel
      have hnone : muLoop f (Code.comp dec Code.fst) e0 0 f = none := by
        apply muLoop_nonzero_none
        intro z
        rcases hcomp1 with ⟨fd, hfd⟩
        refine ⟨fd + 2, ?_⟩
        simp only [evalFuel, unpair_pair]
        exact evalFuel_mono (by omega : fd ≤ fd + 1) hfd
      rw [hnone] at hfuel
      contradiction
  · rcases hcomp0 with ⟨fd, hfd⟩
    have hhalt : Halts diag e0 := by
      refine ⟨0, fd + 3, ?_⟩
      simp only [diag, evalFuel]
      have hfd' : evalFuel (fd + 1) dec e0 = some 0 := evalFuel_mono (by omega : fd ≤ fd + 1) hfd
      have hcomp : evalFuel (fd + 2) (Code.comp dec Code.fst) (pair e0 0) = some 0 := by
        simp only [evalFuel, unpair_pair]
        exact hfd'
      cases hrem : fd + 2 with
      | zero => omega
      | succ r =>
        simp only [muLoop]
        rw [← hrem, hcomp]
    apply hnhalt
    unfold HaltDiag
    rwa [decodeCode_encodeCode]

/-! ### Encoding Words and Constructing wWordCode -/

def Gen.tag : Gen → Nat
  | .a => 0
  | .aInv => 1
  | .b => 2
  | .bInv => 3

def encodeWord : Word → Nat
  | [] => 0
  | g :: gs => 1 + g.tag + 4 * encodeWord gs

theorem encodeWord_inj {w1 w2 : Word} (h : encodeWord w1 = encodeWord w2) : w1 = w2 := by
  induction w1 generalizing w2 with
  | nil =>
    cases w2 with
    | nil => rfl
    | cons g gs => simp only [encodeWord] at h; omega
  | cons g1 gs1 ih =>
    cases w2 with
    | nil => simp only [encodeWord] at h; omega
    | cons g2 gs2 =>
      simp only [encodeWord] at h
      have htag1 : g1.tag < 4 := by cases g1 <;> decide
      have htag2 : g2.tag < 4 := by cases g2 <;> decide
      have hsub : g1.tag + 4 * encodeWord gs1 = g2.tag + 4 * encodeWord gs2 := by omega
      have hmod2 : (g1.tag + 4 * encodeWord gs1) % 4 = (g2.tag + 4 * encodeWord gs2) % 4 :=
        congrArg (· % 4) hsub
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt htag1, Nat.mod_eq_of_lt htag2] at hmod2
      have hg : g1 = g2 := by cases g1 <;> cases g2 <;> simp [Gen.tag] at hmod2 <;> rfl
      subst hg
      have hgs : encodeWord gs1 = encodeWord gs2 := by omega
      rw [ih hgs]

theorem computes_zero (x : Nat) : Computes Code.zero x 0 := ⟨1, by simp [evalFuel]⟩
theorem computes_succ (x : Nat) : Computes Code.succ x (x + 1) := ⟨1, by simp [evalFuel]⟩
theorem computes_fst (x : Nat) : Computes Code.fst x (unpair x).1 := ⟨1, by simp [evalFuel]⟩
theorem computes_snd (x : Nat) : Computes Code.snd x (unpair x).2 := ⟨1, by simp [evalFuel]⟩

theorem computes_pairCode {f g : Code} {x a b : Nat}
    (hf : Computes f x a) (hg : Computes g x b) :
    Computes (Code.pairCode f g) x (pair a b) := by
  rcases hf with ⟨f1, hf1⟩
  rcases hg with ⟨f2, hf2⟩
  let m := max f1 f2
  refine ⟨m + 1, ?_⟩
  simp only [evalFuel]
  rw [evalFuel_mono (Nat.le_max_left f1 f2) hf1, evalFuel_mono (Nat.le_max_right f1 f2) hf2]

theorem computes_comp {f g : Code} {x y z : Nat}
    (hg : Computes g x y) (hf : Computes f y z) :
    Computes (Code.comp f g) x z := by
  rcases hg with ⟨f1, hf1⟩
  rcases hf with ⟨f2, hf2⟩
  let m := max f1 f2
  refine ⟨m + 1, ?_⟩
  simp only [evalFuel]
  rw [evalFuel_mono (Nat.le_max_left f1 f2) hf1]
  exact evalFuel_mono (Nat.le_max_right f1 f2) hf2

def idCode : Code := Code.pairCode Code.fst Code.snd

theorem computes_id (x : Nat) : Computes idCode x x := by
  have h := computes_pairCode (computes_fst x) (computes_snd x)
  rwa [pair_unpair] at h

theorem computes_prec {g h : Code} (F : Nat → Nat → Nat)
    (hg : ∀ a, Computes g a (F a 0))
    (hh : ∀ a k, Computes h (pair a (pair k (F a k))) (F a (k + 1))) :
    ∀ a y, Computes (Code.prec g h) (pair a y) (F a y) := by
  intro a y
  suffices hsuff : ∃ fuel, precLoop fuel g h a y = some (F a y) by
    rcases hsuff with ⟨fuel, hfuel⟩
    refine ⟨fuel + 1, ?_⟩
    simp only [evalFuel, unpair_pair]
    exact hfuel
  induction y with
  | zero =>
    rcases hg a with ⟨f, hf⟩
    exact ⟨f, by simp only [precLoop]; exact hf⟩
  | succ k ih =>
    rcases ih with ⟨f1, hf1⟩
    rcases hh a k with ⟨f2, hf2⟩
    let m := max f1 f2
    refine ⟨m, ?_⟩
    simp only [precLoop]
    have hm1 : precLoop m g h a k = some (F a k) :=
      precLoop_mono (fun hle heq => evalFuel_mono hle heq) (Nat.le_max_left f1 f2) hf1
    rw [hm1]
    exact evalFuel_mono (Nat.le_max_right f1 f2) hf2

def constCode : Nat → Code
  | 0 => Code.zero
  | n + 1 => Code.comp Code.succ (constCode n)

theorem computes_const (n x : Nat) : Computes (constCode n) x n := by
  induction n with
  | zero => exact computes_zero x
  | succ k ih => exact computes_comp ih (computes_succ k)

def addCode : Code :=
  Code.prec idCode (Code.comp Code.succ (Code.comp Code.snd Code.snd))

theorem computes_add (a y : Nat) : Computes addCode (pair a y) (a + y) := by
  apply computes_prec (fun a y => a + y)
  · intro a0
    simpa only [Nat.add_zero] using computes_id a0
  · intro a0 k
    have h1 := computes_snd (pair a0 (pair k (a0 + k)))
    simp only [unpair_pair] at h1
    have h2 := computes_comp h1 (computes_snd (pair k (a0 + k)))
    simp only [unpair_pair] at h2
    exact computes_comp h2 (computes_succ (a0 + k))

def sub1Code : Code :=
  Code.comp (Code.prec Code.zero (Code.comp Code.fst Code.snd)) (Code.pairCode Code.zero idCode)

theorem computes_sub1 (y : Nat) : Computes sub1Code y (y - 1) := by
  have hp : ∀ a0 k0, Computes (Code.prec Code.zero (Code.comp Code.fst Code.snd)) (pair a0 k0) (k0 - 1) := by
    apply computes_prec (fun _ k0 => k0 - 1)
    · intro a0; exact computes_zero a0
    · intro a0 k
      have h1 := computes_snd (pair a0 (pair k (k - 1)))
      simp only [unpair_pair] at h1
      have h2 := computes_comp h1 (computes_fst (pair k (k - 1)))
      simp only [unpair_pair] at h2
      simpa only [Nat.add_sub_cancel] using h2
  have hpair := computes_pairCode (computes_zero y) (computes_id y)
  exact computes_comp hpair (hp 0 y)

def mulCode : Code :=
  Code.prec Code.zero (Code.comp addCode (Code.pairCode Code.fst (Code.comp Code.snd Code.snd)))

theorem computes_mul (a y : Nat) : Computes mulCode (pair a y) (a * y) := by
  apply computes_prec (fun a y => a * y)
  · intro a0
    simpa only [Nat.mul_zero] using computes_zero a0
  · intro a0 k
    have h1 := computes_fst (pair a0 (pair k (a0 * k)))
    simp only [unpair_pair] at h1
    have h2 := computes_snd (pair a0 (pair k (a0 * k)))
    simp only [unpair_pair] at h2
    have h3 := computes_comp h2 (computes_snd (pair k (a0 * k)))
    simp only [unpair_pair] at h3
    have h4 := computes_pairCode h1 h3
    have h5 := computes_comp h4 (computes_add a0 (a0 * k))
    have heq : a0 + a0 * k = a0 * (k + 1) := by rw [Nat.mul_succ, Nat.add_comm]
    rwa [heq] at h5

def mul2Code : Code := Code.comp mulCode (Code.pairCode (constCode 2) idCode)
def mul4Code : Code := Code.comp mulCode (Code.pairCode (constCode 4) idCode)

theorem computes_mul2 (x : Nat) : Computes mul2Code x (2 * x) :=
  computes_comp (computes_pairCode (computes_const 2 x) (computes_id x)) (computes_mul 2 x)

theorem computes_mul4 (x : Nat) : Computes mul4Code x (4 * x) :=
  computes_comp (computes_pairCode (computes_const 4 x) (computes_id x)) (computes_mul 4 x)

def PSeqStepCode : Code :=
  -- input: pair _ (pair k P_k) -> P_k * (2 * P_k + 1)
  let pk := Code.comp Code.snd Code.snd
  let twoPk1 := Code.comp Code.succ (Code.comp mul2Code pk)
  Code.comp mulCode (Code.pairCode pk twoPk1)

def PSeqCode : Code :=
  Code.comp (Code.prec (constCode 3) PSeqStepCode) (Code.pairCode Code.zero idCode)

theorem computes_PSeq (m : Nat) : Computes PSeqCode m (PSeq m) := by
  have hp : ∀ a0 k0, Computes (Code.prec (constCode 3) PSeqStepCode) (pair a0 k0) (PSeq k0) := by
    apply computes_prec (fun _ k0 => PSeq k0)
    · intro a0; exact computes_const 3 a0
    · intro a0 k
      have hpk1 := computes_snd (pair a0 (pair k (PSeq k)))
      simp only [unpair_pair] at hpk1
      have hpk := computes_comp hpk1 (computes_snd (pair k (PSeq k)))
      simp only [unpair_pair] at hpk
      have h2pk := computes_comp hpk (computes_mul2 (PSeq k))
      have h2pk1 := computes_comp h2pk (computes_succ (2 * PSeq k))
      have hpair := computes_pairCode hpk h2pk1
      have hmul := computes_comp hpair (computes_mul (PSeq k) (2 * PSeq k + 1))
      exact hmul
  exact computes_comp (computes_pairCode (computes_zero m) (computes_id m)) (hp 0 m)

def DSeqCode : Code :=
  let twoP_sub1 := Code.comp sub1Code (Code.comp mul2Code PSeqCode)
  Code.comp mulCode (Code.pairCode PSeqCode twoP_sub1)

theorem computes_DSeq (m : Nat) : Computes DSeqCode m (DSeq m) := by
  have hp := computes_PSeq m
  have h2p := computes_comp hp (computes_mul2 (PSeq m))
  have h2p1 := computes_comp h2p (computes_sub1 (2 * PSeq m))
  have hpair := computes_pairCode hp h2p1
  exact computes_comp hpair (computes_mul (PSeq m) (2 * PSeq m - 1))

def repACode : Code :=
  -- pair x D -> iterate (y ↦ 4 * y + 1) D times starting at x
  let step := Code.comp Code.succ (Code.comp mul4Code (Code.comp Code.snd Code.snd))
  Code.prec idCode step

def repAInvCode : Code :=
  -- pair x D -> iterate (y ↦ 4 * y + 2) D times starting at x
  let step := Code.comp (constCode 2) (Code.zero) -- dummy placeholder? No! succ(succ(4*y))
  let step2 := Code.comp Code.succ (Code.comp Code.succ (Code.comp mul4Code (Code.comp Code.snd Code.snd)))
  Code.prec idCode step2

private def rep1Fn (x : Nat) : Nat → Nat
  | 0 => x
  | k + 1 => 4 * rep1Fn x k + 1

private def rep2Fn (x : Nat) : Nat → Nat
  | 0 => x
  | k + 1 => 4 * rep2Fn x k + 2

private theorem encodeWord_rep_a (n : Nat) (w : Word) :
    encodeWord (List.replicate n Gen.a ++ w) = rep1Fn (encodeWord w) n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append]
    simp only [encodeWord, Gen.tag, rep1Fn, ih]
    omega

private theorem encodeWord_rep_aInv (n : Nat) (w : Word) :
    encodeWord (List.replicate n Gen.aInv ++ w) = rep2Fn (encodeWord w) n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append]
    simp only [encodeWord, Gen.tag, rep2Fn, ih]
    omega

theorem computes_repA (x D : Nat) : Computes repACode (pair x D) (rep1Fn x D) := by
  apply computes_prec rep1Fn
  · intro a0; exact computes_id a0
  · intro a0 k
    have h1 := computes_snd (pair a0 (pair k (rep1Fn a0 k)))
    simp only [unpair_pair] at h1
    have h2 := computes_comp h1 (computes_snd (pair k (rep1Fn a0 k)))
    simp only [unpair_pair] at h2
    have h3 := computes_comp h2 (computes_mul4 (rep1Fn a0 k))
    exact computes_comp h3 (computes_succ (4 * rep1Fn a0 k))

theorem computes_repAInv (x D : Nat) : Computes repAInvCode (pair x D) (rep2Fn x D) := by
  apply computes_prec rep2Fn
  · intro a0; exact computes_id a0
  · intro a0 k
    have h1 := computes_snd (pair a0 (pair k (rep2Fn a0 k)))
    simp only [unpair_pair] at h1
    have h2 := computes_comp h1 (computes_snd (pair k (rep2Fn a0 k)))
    simp only [unpair_pair] at h2
    have h3 := computes_comp h2 (computes_mul4 (rep2Fn a0 k))
    have h4 := computes_comp h3 (computes_succ (4 * rep2Fn a0 k))
    have h5 := computes_comp h4 (computes_succ (4 * rep2Fn a0 k + 1))
    have heq : 4 * rep2Fn a0 k + 1 + 1 = 4 * rep2Fn a0 k + 2 := by omega
    rwa [heq] at h5

def addBCode : Code :=
  -- x ↦ 4 * x + 3
  Code.comp Code.succ (Code.comp Code.succ (Code.comp Code.succ mul4Code))

def addBInvCode : Code :=
  -- x ↦ 4 * x + 4
  Code.comp Code.succ addBCode

theorem computes_addB (x : Nat) : Computes addBCode x (4 * x + 3) := by
  have h1 := computes_mul4 x
  have h2 := computes_comp h1 (computes_succ (4 * x))
  have h3 := computes_comp h2 (computes_succ (4 * x + 1))
  have h4 := computes_comp h3 (computes_succ (4 * x + 2))
  have heq : 4 * x + 2 + 1 = 4 * x + 3 := by omega
  rwa [heq] at h4

theorem computes_addBInv (x : Nat) : Computes addBInvCode x (4 * x + 4) := by
  have h1 := computes_addB x
  have h2 := computes_comp h1 (computes_succ (4 * x + 3))
  have heq : 4 * x + 3 + 1 = 4 * x + 4 := by omega
  rwa [heq] at h2

private theorem wWord_expanded (m : Nat) :
    let D := DSeq m
    wWord m = [Gen.bInv] ++ (List.replicate D Gen.aInv ++ ([Gen.bInv] ++
      (List.replicate D Gen.a ++ ([Gen.b] ++ (List.replicate D Gen.aInv ++
      ([Gen.b] ++ List.replicate D Gen.a)))))) := by
  intro D
  unfold wWord Word.comm
  have hbinv : Word.inv [Gen.b] = [Gen.bInv] := rfl
  have hconj_inv : Word.inv (List.replicate D Gen.aInv ++ [Gen.b] ++ List.replicate D Gen.a) =
      List.replicate D Gen.aInv ++ [Gen.bInv] ++ List.replicate D Gen.a := by
    unfold Word.inv
    simp only [List.reverse_append, List.reverse_replicate, List.reverse_cons, List.reverse_nil,
               List.nil_append, List.map_append, List.map_replicate, List.map_cons, List.map_nil,
               Gen.inv, List.append_assoc]
  dsimp only
  rw [hbinv, hconj_inv]
  simp only [List.append_assoc]
  rfl

def wWordCode : Code :=
  let s1 := Code.comp repACode (Code.pairCode Code.zero DSeqCode)
  let s2 := Code.comp addBCode s1
  let s3 := Code.comp repAInvCode (Code.pairCode s2 DSeqCode)
  let s4 := Code.comp addBCode s3
  let s5 := Code.comp repACode (Code.pairCode s4 DSeqCode)
  let s6 := Code.comp addBInvCode s5
  let s7 := Code.comp repAInvCode (Code.pairCode s6 DSeqCode)
  Code.comp addBInvCode s7

theorem computes_wWord (m : Nat) : Computes wWordCode m (encodeWord (wWord m)) := by
  rw [wWord_expanded]
  let D := DSeq m
  have hD := computes_DSeq m
  have hw0 : encodeWord (List.replicate D Gen.a) = rep1Fn 0 D := by
    simpa only [List.append_nil, encodeWord] using encodeWord_rep_a D []
  have h1 := computes_comp (computes_pairCode (computes_zero m) hD) (computes_repA 0 D)
  rw [← hw0] at h1
  have hw1 : encodeWord ([Gen.b] ++ List.replicate D Gen.a) = 4 * encodeWord (List.replicate D Gen.a) + 3 := by
    simp [encodeWord, Gen.tag]; omega
  have h2 := computes_comp h1 (computes_addB _)
  rw [← hw1] at h2
  have hw2 : encodeWord (List.replicate D Gen.aInv ++ ([Gen.b] ++ List.replicate D Gen.a)) =
      rep2Fn (encodeWord ([Gen.b] ++ List.replicate D Gen.a)) D := encodeWord_rep_aInv D _
  have h3 := computes_comp (computes_pairCode h2 hD) (computes_repAInv _ D)
  rw [← hw2] at h3
  have hw3 : encodeWord ([Gen.b] ++ (List.replicate D Gen.aInv ++ ([Gen.b] ++ List.replicate D Gen.a))) =
      4 * encodeWord (List.replicate D Gen.aInv ++ ([Gen.b] ++ List.replicate D Gen.a)) + 3 := by
    simp [encodeWord, Gen.tag]; omega
  have h4 := computes_comp h3 (computes_addB _)
  rw [← hw3] at h4
  have hw4 : encodeWord (List.replicate D Gen.a ++ ([Gen.b] ++ (List.replicate D Gen.aInv ++ ([Gen.b] ++ List.replicate D Gen.a)))) =
      rep1Fn (encodeWord ([Gen.b] ++ (List.replicate D Gen.aInv ++ ([Gen.b] ++ List.replicate D Gen.a)))) D :=
    encodeWord_rep_a D _
  have h5 := computes_comp (computes_pairCode h4 hD) (computes_repA _ D)
  rw [← hw4] at h5
  have hw5 : encodeWord ([Gen.bInv] ++ (List.replicate D Gen.a ++ ([Gen.b] ++ (List.replicate D Gen.aInv ++ ([Gen.b] ++ List.replicate D Gen.a))))) =
      4 * encodeWord (List.replicate D Gen.a ++ ([Gen.b] ++ (List.replicate D Gen.aInv ++ ([Gen.b] ++ List.replicate D Gen.a)))) + 4 := by
    simp [encodeWord, Gen.tag]; omega
  have h6 := computes_comp h5 (computes_addBInv _)
  rw [← hw5] at h6
  have hw6 : encodeWord (List.replicate D Gen.aInv ++ ([Gen.bInv] ++ (List.replicate D Gen.a ++ ([Gen.b] ++ (List.replicate D Gen.aInv ++ ([Gen.b] ++ List.replicate D Gen.a)))))) =
      rep2Fn (encodeWord ([Gen.bInv] ++ (List.replicate D Gen.a ++ ([Gen.b] ++ (List.replicate D Gen.aInv ++ ([Gen.b] ++ List.replicate D Gen.a)))))) D :=
    encodeWord_rep_aInv D _
  have h7 := computes_comp (computes_pairCode h6 hD) (computes_repAInv _ D)
  rw [← hw6] at h7
  have hw7 : encodeWord ([Gen.bInv] ++ (List.replicate D Gen.aInv ++ ([Gen.bInv] ++ (List.replicate D Gen.a ++ ([Gen.b] ++ (List.replicate D Gen.aInv ++ ([Gen.b] ++ List.replicate D Gen.a))))))) =
      4 * encodeWord (List.replicate D Gen.aInv ++ ([Gen.bInv] ++ (List.replicate D Gen.a ++ ([Gen.b] ++ (List.replicate D Gen.aInv ++ ([Gen.b] ++ List.replicate D Gen.a)))))) + 4 := by
    simp [encodeWord, Gen.tag]; omega
  have h8 := computes_comp h7 (computes_addBInv _)
  rwa [← hw7] at h8

def flipCode (c : Code) : Code :=
  -- maps 1 ↦ 0 and 0 ↦ 1
  Code.comp (Code.prec (constCode 1) Code.zero) (Code.pairCode Code.zero c)

theorem computes_flip_zero {c : Code} {x : Nat} (h : Computes c x 0) :
    Computes (flipCode c) x 1 := by
  have hp : ∀ a0 k0, Computes (Code.prec (constCode 1) Code.zero) (pair a0 k0) (if k0 = 0 then 1 else 0) := by
    apply computes_prec (fun _ k0 => if k0 = 0 then 1 else 0)
    · intro a0; exact computes_const 1 a0
    · intro a0 k; exact computes_zero _
  have hpair := computes_pairCode (computes_zero x) h
  unfold flipCode
  simpa using computes_comp hpair (hp 0 0)

theorem computes_flip_one {c : Code} {x : Nat} (h : Computes c x 1) :
    Computes (flipCode c) x 0 := by
  have hp : ∀ a0 k0, Computes (Code.prec (constCode 1) Code.zero) (pair a0 k0) (if k0 = 0 then 1 else 0) := by
    apply computes_prec (fun _ k0 => if k0 = 0 then 1 else 0)
    · intro a0; exact computes_const 1 a0
    · intro a0 k; exact computes_zero _
  have hpair := computes_pairCode (computes_zero x) h
  unfold flipCode
  simpa using computes_comp hpair (hp 0 1)

/-! ## Section 7: Computable Profinite Group, Subgroup L, and Resolution of Problem 15(a) -/

def R_halt (m t : Nat) : Bool :=
  (evalFuel t (decodeCode m) m).isSome

theorem haltDiag_iff_R_halt (m : Nat) : HaltDiag m ↔ ∃ t, R_halt m t = true := by
  unfold HaltDiag R_halt Halts Computes
  constructor
  · rintro ⟨y, t, ht⟩
    exact ⟨t, by rw [ht]; rfl⟩
  · rintro ⟨t, ht⟩
    cases hev : evalFuel t (decodeCode m) m with
    | none => rw [hev] at ht; contradiction
    | some y => exact ⟨y, t, hev⟩

def stageSize (s : Nat) : Nat :=
  let mt := unpair s
  if R_halt mt.1 mt.2 then qSeq mt.1 else 1

theorem stageSize_pos (s : Nat) : 0 < stageSize s := by
  unfold stageSize
  dsimp only
  split
  · have := qSeq_ge_seven (unpair s).1; omega
  · decide

def gaStage (s : Nat) : Perm (stageSize s) :=
  if h : R_halt (unpair s).1 (unpair s).2 = true then
    have hsz : stageSize s = qSeq (unpair s).1 := by unfold stageSize; dsimp only; simp only [h, ↓reduceIte]
    have hq : 0 < qSeq (unpair s).1 := by have := qSeq_ge_seven (unpair s).1; omega
    hsz ▸ aPerm (qSeq (unpair s).1) hq
  else
    Perm.one (stageSize s)

def gbStage (s : Nat) : Perm (stageSize s) :=
  if h : R_halt (unpair s).1 (unpair s).2 = true then
    have hsz : stageSize s = qSeq (unpair s).1 := by unfold stageSize; dsimp only; simp only [h, ↓reduceIte]
    have hq : 3 ≤ qSeq (unpair s).1 := by have := qSeq_ge_seven (unpair s).1; omega
    hsz ▸ bPerm (qSeq (unpair s).1) hq
  else
    Perm.one (stageSize s)

def checkStage (s : Nat) (w : Word) : Bool :=
  decide (evalWord (PermGrp (stageSize s)) (gaStage s) (gbStage s) w = Perm.one (stageSize s))

def inN (w : Word) : Prop :=
  ∀ s : Nat, evalWord (PermGrp (stageSize s)) (gaStage s) (gbStage s) w = Perm.one (stageSize s)

theorem inN_iff_pi1 (w : Word) : inN w ↔ ∀ s : Nat, checkStage s w = true := by
  unfold inN checkStage
  constructor
  · intro h s; exact decide_eq_true (h s)
  · intro h s; exact of_decide_eq_true (h s)

-- Computable inverse system P_n = ∏_{s < n} Perm(stageSize s)
abbrev PLevel (n : Nat) : Type := (i : Fin n) → Perm (stageSize i.val)

def PGrp (n : Nat) : Grp (PLevel n) where
  one _ := Perm.one _
  mul p1 p2 i := (PermGrp _).mul (p1 i) (p2 i)
  inv p i := (PermGrp _).inv (p i)
  mul_assoc x y z := funext fun i => (PermGrp _).mul_assoc (x i) (y i) (z i)
  one_mul x := funext fun i => (PermGrp _).one_mul (x i)
  mul_one x := funext fun i => (PermGrp _).mul_one (x i)
  mul_left_inv x := funext fun i => (PermGrp _).mul_left_inv (x i)

instance (n : Nat) : DecidableEq (PLevel n) := fun p1 p2 =>
  if h : finAll n (fun i => Perm.beq (p1 i) (p2 i)) = true then
    isTrue (funext fun i => Perm.beq_eq_true.mp (finAll_eq_true.mp h i))
  else
    isFalse fun heq => h (finAll_eq_true.mpr fun i => Perm.beq_eq_true.mpr (congrFun heq i))

def proj (n : Nat) (p : PLevel (n + 1)) : PLevel n :=
  fun i => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩

theorem proj_mul (n : Nat) (p1 p2 : PLevel (n + 1)) :
    proj n ((PGrp (n + 1)).mul p1 p2) = (PGrp n).mul (proj n p1) (proj n p2) := rfl

theorem proj_one (n : Nat) : proj n (PGrp (n + 1)).one = (PGrp n).one := rfl

theorem proj_surj (n : Nat) (p : PLevel n) : ∃ q : PLevel (n + 1), proj n q = p := by
  refine ⟨fun i => if h : i.val < n then p ⟨i.val, h⟩ else Perm.one _, ?_⟩
  funext i
  simp [proj, i.isLt]

structure ProfinitePath where
  atLevel : (n : Nat) → PLevel n
  coherent : ∀ n, proj n (atLevel (n + 1)) = atLevel n

def pathA : ProfinitePath where
  atLevel n i := gaStage i.val
  coherent _ := rfl

def pathB : ProfinitePath where
  atLevel n i := gbStage i.val
  coherent _ := rfl

private theorem evalWord_PLevel (n : Nat) (w : Word) (i : Fin n) :
    evalWord (PGrp n) (pathA.atLevel n) (pathB.atLevel n) w i =
      evalWord (PermGrp (stageSize i.val)) (gaStage i.val) (gbStage i.val) w := by
  induction w with
  | nil => rfl
  | cons g gs ih =>
    simp only [evalWord]
    have hgen : evalGen (PGrp n) (pathA.atLevel n) (pathB.atLevel n) g i =
        evalGen (PermGrp (stageSize i.val)) (gaStage i.val) (gbStage i.val) g := by
      cases g <;> rfl
    change (PermGrp (stageSize i.val)).mul (evalGen (PGrp n) (pathA.atLevel n) (pathB.atLevel n) g i)
        (evalWord (PGrp n) (pathA.atLevel n) (pathB.atLevel n) gs i) = _
    rw [hgen, ih]

theorem inN_iff_profinite (w : Word) :
    inN w ↔ ∀ n : Nat, evalWord (PGrp n) (pathA.atLevel n) (pathB.atLevel n) w = (PGrp n).one := by
  constructor
  · intro hw n
    funext i
    rw [evalWord_PLevel]
    exact hw i.val
  · intro hw s
    have h := congrFun (hw (s + 1)) ⟨s, Nat.lt_succ_self s⟩
    rwa [evalWord_PLevel] at h

-- Normal subgroup properties of inN
theorem inN_nil : inN [] := fun _ => rfl

theorem inN_append {u v : Word} (hu : inN u) (hv : inN v) : inN (u ++ v) := by
  intro s
  rw [evalWord_append, hu s, hv s]
  exact (PermGrp (stageSize s)).one_mul _

theorem inN_inv {u : Word} (hu : inN u) : inN (Word.inv u) := by
  intro s
  rw [evalWord_inv, hu s]
  exact (PermGrp (stageSize s)).inv_one

theorem inN_conj {u g : Word} (hu : inN u) : inN (g ++ u ++ Word.inv g) := by
  intro s
  simp only [evalWord_append, evalWord_inv, hu s]
  have h1 : Perm.one (stageSize s) = (PermGrp (stageSize s)).one := rfl
  rw [h1, (PermGrp (stageSize s)).mul_one]
  exact (PermGrp (stageSize s)).mul_right_inv _

theorem inN_cancel (u v : Word) (g : Gen) : inN (u ++ [g, g.inv] ++ v) ↔ inN (u ++ v) := by
  have hev : ∀ s, evalWord (PermGrp (stageSize s)) (gaStage s) (gbStage s) (u ++ [g, g.inv] ++ v) =
      evalWord (PermGrp (stageSize s)) (gaStage s) (gbStage s) (u ++ v) := by
    intro s
    simp only [evalWord_append, evalWord, (PermGrp (stageSize s)).mul_one]
    have hgg : (PermGrp (stageSize s)).mul (evalGen (PermGrp (stageSize s)) (gaStage s) (gbStage s) g)
        (evalGen (PermGrp (stageSize s)) (gaStage s) (gbStage s) g.inv) = Perm.one (stageSize s) := by
      cases g
      · exact (PermGrp _).mul_right_inv _
      · exact (PermGrp _).mul_left_inv _
      · exact (PermGrp _).mul_right_inv _
      · exact (PermGrp _).mul_left_inv _
    have h1 : Perm.one (stageSize s) = (PermGrp (stageSize s)).one := rfl
    rw [hgg, h1, (PermGrp (stageSize s)).mul_one]
  constructor
  · intro h s; rw [← hev s]; exact h s
  · intro h s; rw [hev s]; exact h s

-- Effective Residual Finiteness (e.r.f.):
-- For any w ∉ N, bounded/unbounded search on checkStage s w = false finds a finite group Perm q
-- and a group homomorphism r : Word → Perm q killing N and keeping w non-trivial.
theorem effective_residual_finiteness (w : Word) (hw : ¬ inN w) :
    ∃ s : Nat,
      checkStage s w = false ∧
      let q := stageSize s
      let r : Word → Perm q := evalWord (PermGrp q) (gaStage s) (gbStage s)
      (0 < q) ∧
      (∀ u v, r (u ++ v) = (PermGrp q).mul (r u) (r v)) ∧
      (∀ u, inN u → r u = Perm.one q) ∧
      (r w ≠ Perm.one q) := by
  have hex : ∃ s, checkStage s w = false := by
    by_cases h : ∃ s, checkStage s w = false
    · exact h
    · exfalso
      apply hw
      rw [inN_iff_pi1]
      intro s
      cases hc : checkStage s w with
      | true => rfl
      | false => exact False.elim (h ⟨s, hc⟩)
  rcases hex with ⟨s, hs⟩
  refine ⟨s, hs, stageSize_pos s, ?_, ?_, ?_⟩
  · intro u v; exact evalWord_append (PermGrp (stageSize s)) (gaStage s) (gbStage s) u v
  · intro u hu; exact hu s
  · intro heq
    have htrue : checkStage s w = true := decide_eq_true heq
    rw [htrue] at hs
    contradiction

-- Separation of wWord m via R_halt
private theorem evalWord_cast {q1 q2 : Nat} (hq1 hq2 : q1 = q2) (a1 b1 : Perm q1) (a2 b2 : Perm q2)
    (ha : hq1 ▸ a1 = a2) (hb : hq2 ▸ b1 = b2) (w : Word) :
    (evalWord (PermGrp q1) a1 b1 w = Perm.one q1) ↔
      (evalWord (PermGrp q2) a2 b2 w = Perm.one q2) := by
  subst hq1
  subst ha
  subst hb
  exact Iff.rfl

private theorem eval_ga_gb_at_true_raw {s : Nat}
    (hR : R_halt (unpair s).1 (unpair s).2 = true) (w : Word) :
    (evalWord (PermGrp (stageSize s)) (gaStage s) (gbStage s) w = Perm.one (stageSize s)) ↔
      (let q := qSeq (unpair s).1
       have hq7 : 7 ≤ q := qSeq_ge_seven (unpair s).1
       evalWord (PermGrp q) (aPerm q (by omega)) (bPerm q (by omega)) w = Perm.one q) := by
  have hsz : stageSize s = qSeq (unpair s).1 := by unfold stageSize; dsimp only; simp only [hR, ↓reduceIte]
  have hsz_symm : qSeq (unpair s).1 = stageSize s := hsz.symm
  have hq7 : 7 ≤ qSeq (unpair s).1 := qSeq_ge_seven (unpair s).1
  have ha : hsz_symm ▸ aPerm (qSeq (unpair s).1) (by omega) = gaStage s := by
    simp only [gaStage, hR, ↓reduceDIte]
  have hb : hsz_symm ▸ bPerm (qSeq (unpair s).1) (by omega) = gbStage s := by
    simp only [gbStage, hR, ↓reduceDIte]
  exact (evalWord_cast hsz_symm hsz_symm (aPerm (qSeq (unpair s).1) (by omega))
    (bPerm (qSeq (unpair s).1) (by omega)) (gaStage s) (gbStage s) ha hb w).symm

theorem wWord_not_inN_iff_halt (m : Nat) : ¬ inN (wWord m) ↔ HaltDiag m := by
  rw [haltDiag_iff_R_halt]
  constructor
  · intro hnin
    by_cases hex : ∃ t, R_halt m t = true
    · exact hex
    · exfalso
      apply hnin
      intro s
      cases hRs : R_halt (unpair s).1 (unpair s).2 with
      | false =>
        simp only [gaStage, gbStage, hRs]
        suffices ∀ w : Word, evalWord (PermGrp (stageSize s)) (Perm.one (stageSize s)) (Perm.one (stageSize s)) w = Perm.one (stageSize s) from
          this (wWord m)
        intro w
        induction w with
        | nil => rfl
        | cons g gs ih =>
          simp only [evalWord, ih]
          have hgen : evalGen (PermGrp (stageSize s)) (Perm.one (stageSize s)) (Perm.one (stageSize s)) g = Perm.one (stageSize s) := by
            cases g
            · rfl
            · exact (PermGrp _).inv_one
            · rfl
            · exact (PermGrp _).inv_one
          rw [hgen]
          exact (PermGrp _).one_mul _
      | true =>
        rw [eval_ga_gb_at_true_raw hRs]
        have hne : (unpair s).1 ≠ m := by
          intro heq
          apply hex
          exact ⟨(unpair s).2, by rw [← heq]; exact hRs⟩
        rcases Nat.lt_trichotomy (unpair s).1 m with hlt | heq | hgt
        · exact eval_wWord_lt hlt
        · exact False.elim (hne heq)
        · exact eval_wWord_gt hgt
  · rintro ⟨t, ht⟩ hin
    let s := pair m t
    have hunp : unpair s = (m, t) := unpair_pair m t
    have hRs : R_halt (unpair s).1 (unpair s).2 = true := by rw [hunp]; exact ht
    have hs := hin s
    rw [eval_ga_gb_at_true_raw hRs] at hs
    have hm_eq : (unpair s).1 = m := congrArg Prod.fst hunp
    have eval_eq : ∀ {n : Nat}, n = m →
        (let q := qSeq n; have hq7 : 7 ≤ q := qSeq_ge_seven n;
         evalWord (PermGrp q) (aPerm q (by omega)) (bPerm q (by omega)) (wWord m) ≠ Perm.one q) := by
      intro n hn
      subst hn
      exact eval_wWord_eq n
    exact eval_eq hm_eq hs

theorem word_problem_undecidable :
    ¬ ∃ dec : Code, ∀ w : Word,
      (Computes dec (encodeWord w) 1 ∧ inN w) ∨
      (Computes dec (encodeWord w) 0 ∧ ¬ inN w) := by
  rintro ⟨dec, hdec⟩
  apply haltDiag_undecidable
  refine ⟨Code.comp (flipCode dec) wWordCode, ?_⟩
  intro m
  rcases hdec (wWord m) with ⟨h1, hin⟩ | ⟨h0, hnin⟩
  · right
    refine ⟨computes_comp (computes_wWord m) (computes_flip_one h1), ?_⟩
    intro hhalt
    exact ((wWord_not_inN_iff_halt m).mpr hhalt) hin
  · left
    refine ⟨computes_comp (computes_wWord m) (computes_flip_zero h0), ?_⟩
    exact (wWord_not_inN_iff_halt m).mp hnin

/--
  Main Resolution of Andre Nies's Problem 15(a) (arXiv:2507.03972, L358):
  There exists a finitely generated (2-generated) group L = F_2 / N such that:
  (1) L has a Π_1^0 word problem (N is co-c.e., decided by ∀ s, checkStage s w = true),
  (2) L is effectively residually finite (effective search on checkStage witnesses non-triviality in a finite quotient Perm q),
  (3) L embeds into the computable profinite inverse limit ∏_s Perm(stageSize s) via two computable paths (pathA, pathB), and
  (4) L has unsolvable word problem (no μ-recursive Code decides w ∈ N).
-/
theorem nies_problem_15a_affirmative :
    (∀ w, inN w ↔ ∀ s : Nat, checkStage s w = true) ∧
    (inN [] ∧ (∀ u v, inN u → inN v → inN (u ++ v)) ∧
      (∀ u, inN u → inN (Word.inv u)) ∧
      (∀ u g, inN u → inN (g ++ u ++ Word.inv g)) ∧
      (∀ u v g, inN (u ++ [g, g.inv] ++ v) ↔ inN (u ++ v))) ∧
    (∀ w, ¬ inN w → ∃ s : Nat,
      checkStage s w = false ∧
      let q := stageSize s
      let r : Word → Perm q := evalWord (PermGrp q) (gaStage s) (gbStage s)
      (0 < q) ∧
      (∀ u v, r (u ++ v) = (PermGrp q).mul (r u) (r v)) ∧
      (∀ u, inN u → r u = Perm.one q) ∧
      (r w ≠ Perm.one q)) ∧
    ((∀ n, proj n (pathA.atLevel (n + 1)) = pathA.atLevel n) ∧
      (∀ n, proj n (pathB.atLevel (n + 1)) = pathB.atLevel n) ∧
      (∀ n p, ∃ q, proj n q = p) ∧
      (∀ w, inN w ↔ ∀ n, evalWord (PGrp n) (pathA.atLevel n) (pathB.atLevel n) w = (PGrp n).one)) ∧
    (¬ ∃ dec : Code, ∀ w : Word,
      (Computes dec (encodeWord w) 1 ∧ inN w) ∨
      (Computes dec (encodeWord w) 0 ∧ ¬ inN w)) := by
  refine ⟨inN_iff_pi1, ⟨inN_nil, fun _ _ hu hv => inN_append hu hv, fun _ hu => inN_inv hu,
    fun _ _ hu => inN_conj hu, inN_cancel⟩, effective_residual_finiteness,
    ⟨pathA.coherent, pathB.coherent, proj_surj, inN_iff_profinite⟩,
    word_problem_undecidable⟩

end Nies15a

#print axioms Nies15a.nies_problem_15a_affirmative



