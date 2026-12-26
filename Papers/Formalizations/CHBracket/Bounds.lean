import Formalizations.CHBracket.Sorted

/-!
# Finite inverse bounds through each cut

The bounds witness separation of individual input bits, with an
output position no later in the coordinate order. They will be
recorded alongside the forward tables.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

namespace Codec
variable {I C : Type} [LinearOrder I] {π : ℕ → I} {J : Z → Z}

theorem bounded {T : Type} [TopologicalSpace T] [CompactSpace T] {S : Set T} (h : IsClosed S)
    {f g : T → X} (hf : Continuous f) (hg : Continuous g)
    (P : ℕ → Prop) (sep : ∀ z ∈ S, ∃ i, P i ∧ f z i ≠ g z i) :
    ∃ m, ∀ z ∈ S, ∃ i < m, P i ∧ f z i ≠ g z i := by
  let U (i : {k // P k}) := {z | f z i.val ≠ g z i.val}
  have op (i) : IsOpen (U i) :=
    isOpen_ne_fun ((continuous_apply _).comp hf) ((continuous_apply _).comp hg)
  have sub : S ⊆ ⋃ i, U i := by
    intro z hz
    obtain ⟨i,p,e⟩ := sep z hz
    exact mem_iUnion.mpr ⟨⟨i,p⟩,e⟩
  obtain ⟨B,l⟩ := h.isCompact.elim_finite_subcover U op sub
  obtain ⟨m,k⟩ := Finite.exists_le (fun i : B => i.val.val)
  refine ⟨m+1,fun z hz => ?_⟩
  obtain ⟨i,hi,e⟩ := mem_iUnion₂.mp (l hz)
  exact ⟨i.val,Nat.lt_succ_of_le (k ⟨i,hi⟩),i.property,e⟩

def FirstBound (J : Z → Z) (n m : ℕ) : Prop :=
  ∀ a b : Z, a.1 n ≠ b.1 n → ∃ i < m, (J a).1 i ≠ (J b).1 i

def TailBound (π : ℕ → I) (J : Z → Z) (n m : ℕ) : Prop :=
  ∀ a b : Z, a.1 = b.1 → a.2 n ≠ b.2 n → ∃ i < m, π i ≤ π n ∧ (J a).2 i ≠ (J b).2 i

theorem first_bound (t : Iterated π J) (n : ℕ) : ∃ m, FirstBound J n m := by
  have h : IsClosed {z : Z × Z | z.1.1 n ≠ z.2.1 n} :=
    (isClosed_discrete {z : Bool × Bool | z.1 ≠ z.2}).preimage
      (show Continuous (fun z : Z × Z => (z.1.1 n,z.2.1 n)) from
        ((continuous_apply n).comp continuous_fst.fst).prodMk
          ((continuous_apply n).comp continuous_snd.fst))
  have sep (a : Z × Z) (e : a.1.1 n ≠ a.2.1 n) :
      ∃ i, True ∧ (J a.1).1 i ≠ (J a.2).1 i := by
    obtain ⟨i,k⟩ := Function.ne_iff.mp
      (show (J a.1).1 ≠ (J a.2).1 from fun eq => e (congrFun ((t.first _ _).mp eq) n))
    exact ⟨i,trivial,k⟩
  obtain ⟨m,k⟩ := bounded h (t.cont.fst.comp continuous_fst) (t.cont.fst.comp continuous_snd)
    (fun _ => True) sep
  refine ⟨m,fun a b e => ?_⟩
  obtain ⟨i,l,_,ne⟩ := k (a,b) e
  exact ⟨i,l,ne⟩

theorem tail_bound (t : Iterated π J) (n : ℕ) : ∃ m, TailBound π J n m := by
  have h : IsClosed {z : Z × Z | z.1.2 n ≠ z.2.2 n} :=
    (isClosed_discrete {z : Bool × Bool | z.1 ≠ z.2}).preimage
      (show Continuous (fun z : Z × Z => (z.1.2 n,z.2.2 n)) from
        ((continuous_apply n).comp continuous_fst.snd).prodMk
          ((continuous_apply n).comp continuous_snd.snd))
  have c : IsClosed {z : Z × Z | z.1.1 = z.2.1} := isClosed_eq continuous_fst.fst continuous_snd.fst
  have sep (a : Z × Z) (e : a.1.1 = a.2.1 ∧ a.1.2 n ≠ a.2.2 n) :
      ∃ i, π i ≤ π n ∧ (J a.1).2 i ≠ (J a.2).2 i := by
    by_contra! u
    exact e.2 ((t.atCut _ _ e.1 (π n)).mp u n le_rfl)
  obtain ⟨m,k⟩ := bounded (c.inter h) (t.cont.snd.comp continuous_fst)
    (t.cont.snd.comp continuous_snd) (fun i => π i ≤ π n) sep
  exact ⟨m,fun a b e ne => k (a,b) ⟨e,ne⟩⟩

end Codec

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
