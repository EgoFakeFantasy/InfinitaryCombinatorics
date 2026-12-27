import Formalizations.CHBracket.HereditaryParameter
import Formalizations.CHBracket.SeedMeasure

/-!
# Packaging Vκ and a prescribed parameter

Inaccessibility bounds the size of Vκ by the fixed-point calculation
for the pre-beth function. A single subset of κ can therefore force
both the rank level and the given hereditary parameter into the source.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

variable {κ : Cardinal.{0}}

open Reflection

theorem rank_light (h : κ.IsInaccessible) : Light κ (ZFSet.vonNeumann κ.ord) := by
  let a := ZFSet.vonNeumann κ.ord
  have l := h.aleph0_lt.le
  have b : Reflection.Fits κ ↥a := fits_iff.mpr (by
    rw [show a = ZFSet.vonNeumann κ.ord from rfl,ZFSet.card_vonNeumann,h.preBeth_ord])
  have t := ZFSet.isTransitive_vonNeumann κ.ord
  refine ⟨{a} ∪ a.toSet,Reflection.Fits.plus l (Reflection.Fits.single l _) b,.inl rfl,?_⟩
  rintro x (e|m) y hy
  · obtain rfl : x = a := e
    exact .inr hy
  exact .inr (t.subset_of_mem m hy)

theorem ranked_subset (h : κ.IsInaccessible) {x : Z} (m : Light κ x) :
    ∃ A : Z, A ⊆ K κ ∧ ∀ W : World, K κ ∈ W.U → Test.Recognizes W h.aleph0_lt →
      A ∈ W.U → x ∈ W.U ∧ ZFSet.vonNeumann κ.ord ∈ W.U := by
  obtain ⟨A,s,t⟩ := Collapse.encode h.aleph0_lt (m.pair h.aleph0_lt.le (rank_light h))
  refine ⟨A,s,fun W k r a => ?_⟩
  have p := t W k r a
  have b : ({x,ZFSet.vonNeumann κ.ord} : Z) ∈ W.U :=
    World.down p (ZFSet.mem_pair.mpr (.inr rfl))
  exact ⟨World.down b (ZFSet.mem_pair.mpr (.inl rfl)),World.down b (ZFSet.mem_pair.mpr (.inr rfl))⟩

theorem KModel.range (M : KModel κ) {Y : Type} (s : #Y < κ)
    (f : Y → Z) (h : ∀ y, f y ∈ M.W.U) : ZFSet.range f ∈ M.W.U := by
  obtain ⟨i,⟨b⟩⟩ := Hull.enumeration s
  let G := seq i (f ∘ b)
  have a : G ∈ M.W.U := M.closed i _ fun _ => h _
  refine World.cut (World.union (World.union a)) (.ex (.edge 2 0 1))
    ![G] (by intro k;fin_cases k;exact a) ?_
  intro z
  rw [ZFSet.mem_range]
  constructor
  · rintro ⟨y,rfl⟩
    obtain ⟨j,rfl⟩ := b.surjective y
    have e : (idx j.val).pair (f (b j)) ∈ G := (seq_iff (a := j) (f := f ∘ b)).mpr rfl
    exact ⟨(World.projections e).2,_,World.down M.base (entry j.val),e⟩
  rintro ⟨_,x,_,e⟩
  obtain ⟨j,t⟩ := ZFSet.mem_range.mp (show ZFSet.pair x z ∈ G from e)
  exact ⟨b j,(ZFSet.pair_inj.mp t).2⟩

theorem KModel.omegaClosed (M : KModel κ) (u : ℵ₀ < κ) : M.W.omegaClosed := by
  intro f h
  refine M.range (mk_nat.trans_lt u) _ fun n => M.W.pair ?_ (h n)
  exact World.down M.base (Ordinal.toZFSet_mem_toZFSet_iff.mpr
    ((Ordinal.natCast_lt_omega0 n).trans_le (omega0_le_ord.mpr u.le)))

theorem sectionNine_of_strong (h : IsStronglyRamsey κ) : SectionNine κ := by
  have l := inaccessible h
  refine ⟨l,fun x m => ?_⟩
  obtain ⟨A,s,t⟩ := ranked_subset l m
  obtain ⟨C,a⟩ := h.2 A s
  obtain ⟨u,v⟩ := t C.W C.base (Test.rankPair_iff C.toKModel h.1) a
  exact ⟨C.W,C.size,C.wellorders,u,C.base,v,C.toKModel.omegaClosed h.1,C.seed.measure,C.seed.normal⟩

end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
