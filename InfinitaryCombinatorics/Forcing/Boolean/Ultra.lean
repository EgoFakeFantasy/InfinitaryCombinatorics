import InfinitaryCombinatorics.Forcing.Boolean.Minima
import InfinitaryCombinatorics.Forcing.UltraValues

/-! Exact inclusion bases of free ultrafilters. Directedness and the
decision of every internal subset are read on the same family. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
variable {B : Type} [CompleteBooleanAlgebra B]

open Cardinal

section
variable (M : Structure.{1})

set_predicate Decides_d / decides_m (w a s) in M :=
  ⟪(∀ n ∈ w, n ∈ a → n ∈ s) ∨ (∀ n ∈ w, n ∈ a → ¬ n ∈ s)⟫

set_predicate FilterBase_d / filterBase_m (w A) in M :=
  ⟪(∀ a ∈ A, a ⊆ w ∧ large_sat_l(w,a)) ∧
    (∀ a ∈ A, ∀ b ∈ A, ∃ c ∈ A, c ⊆ a ∧ c ⊆ b) ∧
    ∀ s, s ⊆ w → ∃ a ∈ A, decides_sat_l(w,a,s)⟫

variable {M} (I : kpair_convention_l.Interpretation M)

set_predicate BelowUltra_d / belowUltra_m (w D) in M using I :=
  ⟪∀ A, Formula.satisfies_cardinalLessOrEqual_iff(A,D) → ¬ filterBase_sat_l(w,A)⟫

set_predicate UltraAt_d / ultraAt_m (w κ) in M using I :=
  ⟪Formula.satisfies_isCardinal_iff(κ) ∧
    (∃ A, Formula.satisfies_cardinalLessOrEqual_iff(A,κ) ∧ filterBase_sat_l(w,A)) ∧
    ∀ μ ∈ κ, belowUltra_sat_l(w,μ)⟫

end

def decision (a s : Name B) := subsetValue (bits a) (bits s) ⊔ subsetValue (bits a) (bits s)ᶜ

theorem decision_reads (a s : Name B) :
    Reads (decision a s) (fun U => Decides_d U.model (U.proj naturals) (U.proj a) (U.proj s)) := by
  have pos := Reads.allOf num (p := fun n => (Name.mem n a ⊓ (Name.mem n s)ᶜ)ᶜ)
    (R := fun V n => V.model.mem n (V.proj a) → V.model.mem n (V.proj s)) (by
      intro n V
      simp only [V.compl,V.inf,V.mem,not_and,not_not])
  have neg := Reads.allOf num (p := fun n => (Name.mem n a ⊓ ((Name.mem n s)ᶜ)ᶜ)ᶜ)
    (R := fun V n => V.model.mem n (V.proj a) → ¬ V.model.mem n (V.proj s)) (by
      intro n V
      simp only [V.compl,V.inf,V.mem,not_and,not_not])
  exact fun U => (U.sup _ _).trans (or_congr (pos U) (neg U))

def contained (x y : Name B) : B := ⨅ a, Name.mem a x ⇨ Name.mem a y

theorem contained_reads (x y : Name B) :
    Reads (contained x y) (fun V => V.model.MemberSubset (V.proj x) (V.proj y)) :=
  fun V => (V.subset x y).symm

theorem Point.real_mono (U : Point B) {v w : ℕ → B} (h : v ≤ w) :
    U.model.MemberSubset (U.proj (real v)) (U.proj (real w)) := by
  intro a
  obtain ⟨x,rfl⟩ := U.onto a
  rw [U.mem,U.mem]
  exact fun hx => U.mono hx (iSup_mono fun i => inf_le_inf_right _ (h i))

theorem Point.infinite_family {J : Type} (U : Point B) (v : J → ℕ → B)
    (ok : ∀ j, InfiniteName (v j)) :
    ∀ x, U.model.mem x (U.proj (family (fun j => real (v j)))) →
      U.model.MemberSubset x (U.proj naturals) ∧ Large_d U.model (U.proj naturals) x := by
  have r := Reads.allOf (fun j => real (v j))
    (p := fun x => contained x naturals ⊓ infiniteValue (bits x))
    (R := fun V x => V.model.MemberSubset x (V.proj naturals) ∧ Large_d V.model (V.proj naturals) x)
    (fun x => (contained_reads _ _).conj (large_reads x))
  refine (r U).mp (U.mono U.top (le_iInf fun j => le_of_points fun V _ =>
    (V.inf _ _).mpr ⟨(V.subset _ _).mp (V.real_subset _),?_⟩))
  rw [bits_real, infiniteValue_iff.mpr (ok j)]
  exact V.top

namespace Point
variable (U : Point B) {κ : Cardinal}

theorem ultra_family {F : Set (ℕ → B)} (h : UltraBase F) :
    FilterBase_d U.model (U.proj naturals) (U.proj (family (fun i : F => real i.val))) := by
  let g (i : F) := real i.val
  refine ⟨U.infinite_family (fun i : F => i.val) (fun i => h.1.2.1 _ i.property),?_,?_⟩
  · let p (a b : Name B) := ⨆ k : F, contained (g k) a ⊓ contained (g k) b
    let R := fun (V : Point B) a b => ∃ c, V.model.mem c (V.proj (family g)) ∧
      V.model.MemberSubset c a ∧ V.model.MemberSubset c b
    have read := Reads.allOf g (p := fun a => ⨅ j, p a (g j))
      (R := fun V a => ∀ b, V.model.mem b (V.proj (family g)) → R V a b) fun a =>
        Reads.allOf g (p := p a) (R := fun V b => R V (V.proj a) b) fun b =>
          Reads.someOf g (p := fun c => contained c a ⊓ contained c b)
            (R := fun V c => V.model.MemberSubset c (V.proj a) ∧ V.model.MemberSubset c (V.proj b))
            fun c => (contained_reads c a).conj (contained_reads c b)
    refine (read U).mp (U.mono U.top (le_iInf fun i => le_iInf fun j => ?_))
    obtain ⟨c,hc,ci,cj⟩ := h.1.2.2 i.val i.property j.val j.property
    exact le_iSup_of_le (⟨c,hc⟩ : F) (le_of_points fun V _ => (V.inf _ _).mpr
      ⟨(V.subset _ _).mp (V.real_mono ci),(V.subset _ _).mp (V.real_mono cj)⟩)
  · intro x _
    obtain ⟨s,rfl⟩ := U.onto x
    have read := Reads.someOf g (p := fun a => decision a s)
      (R := fun V a => Decides_d V.model (V.proj naturals) a (V.proj s)) (fun a => decision_reads a s)
    apply (read U).mp
    apply U.mono U.top
    rw [← h.2 (bits s)]
    refine iSup_le fun a => iSup_le fun ha => le_iSup_of_le (⟨a,ha⟩ : F) ?_
    simp [decision,g,bits_real]

theorem below_ultra (h : UltraValue B κ) {J : Type} (g : J → Name B) (lt : #J < κ) :
    BelowUltra_d U.pairs (U.proj naturals) (U.proj (family g)) := by
  intro A le base
  obtain ⟨t,cover⟩ := U.small_cover A g le
  obtain ⟨s,miss⟩ := h.2 J lt (fun j => completeBits (t j)) (fun _ => complete_infinite _)
  let p (x : Name B) := (contained x naturals ⊓ infiniteValue (bits x)) ⇨ (decision x (real s))ᶜ
  have read := Reads.allOf t (p := p) (R := fun V x =>
    V.model.MemberSubset x (V.proj naturals) ∧ Large_d V.model (V.proj naturals) x →
      ¬ Decides_d V.model (V.proj naturals) x (V.proj (real s))) fun x =>
        ((contained_reads _ _).conj (large_reads x)).imp (decision_reads _ _).neg
  have all : U.holds (⨅ j, p (t j)) := by
    refine U.mono U.top (le_iInf fun j => le_of_points fun V _ => ?_)
    unfold p
    rw [V.imp,V.inf,contained_reads,large_reads,V.compl,decision_reads]
    rintro ⟨sub,inf⟩ hit
    rw [V.complete_eq _ sub inf] at hit
    have pos := (decision_reads _ _ V).mpr hit
    rw [decision,bits_real,bits_real] at pos
    exact V.bot (V.mono pos ((le_iSup _ j).trans_eq miss))
  obtain ⟨x,hx,hit⟩ := base.2.2 _ (U.real_subset s)
  exact (read U).mp all x (cover x hx) (base.1 x hx) hit

theorem ultra_at (h : UltraValue B κ) :
    UltraAt_d U.pairs (U.proj naturals) (U.proj (ordName κ.ord)) := by
  have lower : ∀ μ, U.model.mem μ (U.proj (ordName κ.ord)) →
      BelowUltra_d U.pairs (U.proj naturals) μ := by
    apply U.all_smaller (p := fun x => value (args naturals x) (belowUltra_m (.bound 0) (.bound 1)))
      (R := fun V x => BelowUltra_d V.pairs (V.proj naturals) x)
    · intro x V
      rw [← V.truth, belowUltra_sat_l V.pairs V.extensional]
      rfl
    · exact fun V _ g size => V.below_ultra h g size
  obtain ⟨F,size,base⟩ := h.1
  have upper := U.family_le (fun i : F => real i.val) size
  exact ⟨U.initial_of_minimal upper (fun μ hm le => lower μ hm _ le (U.ultra_family base)),
    ⟨_,upper,U.ultra_family base⟩,lower⟩

end Point
end InfinitaryCombinatorics.Forcing.Boolean
