import Formalizations.CHBracket.MeasuredSource

/-!
# From closure under ω-sequences to closure under countable sets

The single sequence hypothesis concerns functions with domain ω.
The set of values is obtained by separation from the double union
of the graph. This also codes all countable ordinal lengths.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical

variable {κ : Cardinal.{0}}

namespace World

def omegaClosed (W : World) : Prop :=
  ∀ f : ℕ → Z, (∀ n, f n ∈ W.U) →
    ZFSet.range (fun n : ℕ => ZFSet.pair (Ordinal.toZFSet n) (f n)) ∈ W.U

theorem projections {P x y : Z} (m : ZFSet.pair x y ∈ P) :
    x ∈ P.sUnion.sUnion ∧ y ∈ P.sUnion.sUnion := by
  have a : ({x,y} : Z) ∈ P.sUnion := ZFSet.mem_sUnion.mpr
    ⟨_,m,ZFSet.mem_pair.mpr (.inr rfl)⟩
  exact ⟨ZFSet.mem_sUnion.mpr ⟨_,a,ZFSet.mem_pair.mpr (.inl rfl)⟩,
    ZFSet.mem_sUnion.mpr ⟨_,a,ZFSet.mem_pair.mpr (.inr rfl)⟩⟩

variable {W : World}

theorem omegaClosed.values (h : W.omegaClosed) (f : ℕ → Z) (m : ∀ n, f n ∈ W.U) :
    ZFSet.range f ∈ W.U := by
  let G := ZFSet.range fun n : ℕ => ZFSet.pair (Ordinal.toZFSet n) (f n)
  have a : G ∈ W.U := h f m
  have b := union (union a)
  refine cut b (.ex (.edge 2 0 1)) ![G] (by intro k;fin_cases k;exact a) ?_
  intro y
  rw [ZFSet.mem_range]
  constructor
  · rintro ⟨n,rfl⟩
    have e : ZFSet.pair (Ordinal.toZFSet n) (f n) ∈ G := ZFSet.mem_range.mpr ⟨n,rfl⟩
    exact ⟨(projections e).2,_,down b (projections e).1,e⟩
  rintro ⟨_,x,_,e⟩
  obtain ⟨n,t⟩ := ZFSet.mem_range.mp (show ZFSet.pair x y ∈ G from e)
  exact ⟨n,(ZFSet.pair_inj.mp t).2⟩

theorem omegaClosed.countable (h : W.omegaClosed) {I : Type} [Countable I]
    (f : I → Z) (m : ∀ n, f n ∈ W.U) : ZFSet.range f ∈ W.U := by
  cases isEmpty_or_nonempty I with
  | inl v =>
    refine cut W.inhabited.some.property (.neg (.eq 0 0)) ![] (fun i => Fin.elim0 i) ?_
    intro z
    rw [ZFSet.mem_range]
    exact ⟨fun ⟨i,_⟩ => isEmptyElim i,fun ⟨_,t⟩ => (t rfl).elim⟩
  | inr v =>
    obtain ⟨e,a⟩ := Countable.exists_injective_nat I
    let g := Function.invFun e
    have eq : ZFSet.range f = ZFSet.range (fun n => f (g n)) := by
      apply ZFSet.ext
      intro z
      rw [ZFSet.mem_range,ZFSet.mem_range]
      exact ⟨fun ⟨i,t⟩ => ⟨e i,by rw [show g (e i) = i from Function.leftInverse_invFun a i];exact t⟩,
        fun ⟨n,t⟩ => ⟨g n,t⟩⟩
    rw [eq]
    exact h.values _ fun _ => m _

theorem omegaClosed.closed (h : W.omegaClosed) (a : K κ ∈ W.U)
    (i : Stage κ) [Countable (Iio i)] (f : Iio i → Z) (m : ∀ t, f t ∈ W.U) :
    seq i f ∈ W.U :=
  h.countable _ fun t => W.pair (down a (entry t.val)) (m t)

end World

end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
