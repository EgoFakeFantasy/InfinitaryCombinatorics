import Formalizations.CHBracket.Reading

/-!
# Discrete data determined by conditions

The join of cones certifying a value is its Boolean truth value.
The dense decision and incompatibility requirements are checked on
actual conditions, without assuming a separative presentation.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

variable {Q I Y : Type} [Preorder Q]

def certified (D : Q → Prop) : Completion Q := ⨆ p, ⨆ _ : D p, cone p

theorem certify {D : Q → Prop} {p : Q} (h : D p) : cone p ≤ certified D :=
  le_iSup_of_le p (le_iSup_of_le h le_rfl)

theorem certified_iff {D : Q → Prop} {p : Q} :
    cone p ≤ certified D ↔ ∀ q ≤ p, ∃ r ≤ q, ∃ y, r ≤ y ∧ D y := by
  constructor
  · intro h q le
    obtain ⟨r,lr,y,hy⟩ := (cone_le_iSup_iff (v := fun y => ⨆ _ : D y, cone y)).mp h q le
    have a : D y := by
      by_contra hn
      exact cone_pos r (bot_unique (hy.trans (iSup_le fun z => (hn z).elim)))
    have ok : cone r ≤ cone y := hy.trans (iSup_le fun _ => le_rfl)
    obtain ⟨s,st,sy⟩ := (cone_compat (p := r) (q := y)).mp
      (by rw [inf_eq_left.mpr ok]; exact cone_pos _)
    exact ⟨s,st.trans lr,y,sy,a⟩
  intro h
  refine cone_le_of_dense fun q l => ?_
  obtain ⟨r,u,y,v,a⟩ := h q l
  exact ⟨r,u,(cone_mono v).trans (certify a)⟩

theorem certified_total {D : Y → Q → Prop}
    (dense : ∀ p, ∃ q ≤ p, ∃ a, D a q) : (⨆ a, certified (D a)) = ⊤ := by
  apply top_unique
  refine order_on_cones fun p _ => cone_le_iSup_iff.mpr fun q _ => ?_
  obtain ⟨t,le,a,h⟩ := dense q
  exact ⟨t,le,a,certify h⟩

theorem certified_anti {D F : Q → Prop} (inc : ∀ p q, D p → F q → ¬ Compatible p q) :
    certified D ⊓ certified F = ⊥ := by
  rw [certified,certified,iSup_inf_eq]
  refine iSup_eq_bot.mpr fun p => ?_
  rw [iSup_inf_eq]
  refine iSup_eq_bot.mpr fun a => ?_
  rw [inf_iSup_eq]
  refine iSup_eq_bot.mpr fun q => ?_
  rw [inf_iSup_eq]
  exact iSup_eq_bot.mpr fun b => not_not.mp (fun h => inc p q a b (cone_compat.mp h))

theorem certified_partition {D : I → Y → Q → Prop}
    (dense : ∀ i p, ∃ q ≤ p, ∃ a, D i a q)
    (down : ∀ i a p q, q ≤ p → D i a p → D i a q)
    (uniq : ∀ i a b p, D i a p → D i b p → a = b) :
    PartitionName (fun i a => certified (D i a)) :=
  ⟨fun i => certified_total (dense i),fun i a b ne =>
    certified_anti (fun _ _ x y ⟨_,l,r⟩ => ne (uniq i a b _
      (down _ _ _ _ l x) (down _ _ _ _ r y)))⟩

variable {D : Λ → Type} [∀ i, Inhabited (D i)]

theorem Plan.uniform {Y : Type} (p : Full D) (f : A Λ → Y) (h : Flat f) (x : A Λ) :
    ∃ q, ∃ l : q ≤ p, ∀ y, f (pull l y) = f x := by
  obtain ⟨S,n,u⟩ := box (B := {y | f y = f x}) (h x)
  let w (i : Λ) := clip n (x i)
  have l := p.part_le S w
  refine ⟨_,l,fun y => u _ ?_⟩
  exact fits_of_part (show p.part S w ≤ p.part S w from le_rfl) y

def writes (i : Λ) (n k : ℕ) (p : Full D) := ∀ y, (p.f y i n).toNat = k

def realRow (D : Λ → Type) [∀ i, Inhabited (D i)] (i : Λ) (n k : ℕ) : Completion (Full D) :=
  certified (writes i n k)

theorem bit_flat (p : Full D) (i : Λ) (n : ℕ) : Flat (fun x => p.f x i n) :=
  fun x => ((digit_flat i (n+1)).comp p.chart.cont x).mono fun _ e =>
    Agree.of_clip e n (Nat.lt_succ_self n)

theorem realRow_name (D : Λ → Type) [∀ i, Inhabited (D i)] (i : Λ) :
    PartitionName (realRow D i) := by
  refine certified_partition (D := fun n k => writes (D := D) i n k) ?_ ?_ ?_
  · intro n p
    obtain ⟨q,l,h⟩ := p.uniform _ (bit_flat p i n) default
    refine ⟨q,l,(p.f default i n).toNat,fun y => congrArg Bool.toNat ?_⟩
    simpa only [Plan.apply_pull] using h y
  · intro n k p q l u y
    simpa only [Plan.apply_pull] using u (Plan.pull l y)
  exact fun _ _ _ _ u v => (u default).symm.trans (v default)

theorem realRow_distinct (D : Λ → Type) [∀ i, Inhabited (D i)] (i j : Λ) (l : i < j) :
    (⨅ n, relationValue (· = ·) (realRow D j n) (realRow D i n)) = ⊥ := by
  refine cone_dense.detect ?_
  rintro _ ⟨p,rfl⟩ h
  have eq (x : A Λ) (n : ℕ) : p.f x j n = p.f x i n := by
    have flat : Flat (fun y => (p.f y j n,p.f y i n)) :=
      fun y => ((bit_flat p j n y).and (bit_flat p i n y)).mono
        fun _ e => Prod.ext e.1 e.2
    obtain ⟨q,u,t⟩ := p.uniform _ flat x
    have decided (y) := Prod.mk.inj (t y)
    simp only [Plan.apply_pull] at decided
    have d := relationValue.decide (R := (· = ·)) (a := (p.f x j n).toNat)
      (b := (p.f x i n).toNat) (v := realRow D j n) (w := realRow D i n) (cone_pos q)
      (certify (fun y => congrArg _ (decided y).1))
      (certify (fun y => congrArg _ (decided y).2)) ((cone_mono u).trans (h.trans (iInf_le _ n)))
    cases a : p.f x j n <;> cases b : p.f x i n <;> simp_all only [Bool.toNat_true,
      Bool.toNat_false,zero_ne_one,one_ne_zero]
  let x : A Λ := fun _ _ => false
  let y : A Λ := Function.update x j (fun _ => true)
  have v : Prev j x y := fun _ a => (Function.update_of_ne a.ne _ _).symm
  have dif : x j ≠ y j := by
    intro e
    have t := congrFun e 0
    simp [x,y] at t
  apply dif
  apply (p.chart.fiber v).mp
  exact (funext (eq x)).trans (((p.chart.prev.mpr v) _ l).trans (funext (eq y)).symm)

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
