import BoundHull

/-! The fixed ground bound and the induction step for the running predictor. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace Bounding

variable {ω W D V b p q r s f g h i j x y n k H Y : M.Domain}

open RowQuotient
variable {α β γ B R C S δ F K N X E L A τ a m y₀ : M.Domain} {U : M.Domain → Prop}
local_alias "later" => extension_l M zf B R B U
local_alias "atRow" => Miller.CheckedAt Z Property ω W b

open YesMetaZFC.SetTheory.Internal
variable {l t G P χ I J : M.Domain}

variable (M : Structure.{u}) in
set_predicate Slot_d / slot_m (J W g i f) in M :=
  ⟪(Formula.satisfies_isEmpty_iff(i) → f = g) ∧
    ∀ j, Formula.satisfies_isSuccessor_iff(i,j) → ∀ v ∈ W, entry_sat_l(v,j,J) → f = v⟫

def EventuallyBounds (M : Structure.{u}) (ω W N h : M.Domain) : Prop :=
  ∀ f, M.mem f W → M.mem f N → Strict_d M ω f h

/-- A sequence in an arbitrary space W, beginning with g and including
every element of the countable hull which belongs to W. -/
theoremₛ slot_sequence (hw : M.IsOmega ω) (count : M.CardinalLessOrEqual pairs N ω)
    (hg : M.mem g W) :
    ∃ F, M.IsSetFunctionFromTo pairs F ω W ∧
      (∀ o, M.mem o ω → (∀ i, ¬ M.mem i o) → Entry_d M o g F) ∧
      ∀ f, M.mem f W → M.mem f N → ∃ k, M.mem k ω ∧ Entry_d M k f F := by
  obtain_dep ⟨J,inj⟩ := count
  let η := (((Definable.nilEnv J).push J).push W).push g
  let φ : BinarySchema 3 := {
    code := closedₛ slot_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have read i f : φ.denote η i f ↔ Slot_d M J W g i f :=
    readₛ slot_sat_l M Z.1 ((η.push i).push f) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  have ord := hw.isOrdinal kp
  obtain_dep ⟨F,fn,pick⟩ := ZFC.uniformize_formula_l pairs Z φ η (X := ω) (Y := W) (by
    intro i _
    by_cases used : ∃ j v, M.SuccessorOf i j ∧ M.mem v W ∧ Entry_d M v j J
    · obtain_dep ⟨j,v,ij,hv,vj⟩ := used
      refine ⟨v,hv,(read i v).mpr ⟨fun empty => (empty j ij.predecessor_mem).elim,?_⟩⟩
      intro k ik u _ uk
      have eq := Structure.SuccessorOf.predecessor_eq Z.1 (ord.mem (inj.1.output_mem_of_pairMember vj)) ij ik
      subst k
      exact inj.2 v u j vj uk ▸ fun _ => Iff.rfl
    exact ⟨g,hg,(read i g).mpr ⟨fun _ _ => Iff.rfl,fun j ij v hv vj => (used ⟨j,v,ij,hv,vj⟩).elim⟩⟩)
  have get i (hi : M.mem i ω) : ∃ f, Entry_d M i f F ∧ Slot_d M J W g i f := by
    obtain_dep ⟨f,_,e⟩ := fn.2.2 i hi
    exact ⟨f,e,(read i f).mp (pick i f e)⟩
  refine ⟨F,fn,?_,?_⟩
  · intro o ho empty
    obtain_dep ⟨v,ov,law⟩ := get o ho
    exact Z.1.eq_of_same_members v g (law.1 empty) ▸ ov
  intro f hf fn'
  obtain_dep ⟨j,hj,fj⟩ := inj.1.2.2 f fn'
  obtain_dep ⟨k,kj,hk⟩ := hw.1.2 j hj
  obtain_dep ⟨v,kv,law⟩ := get k hk
  have eq := Z.1.eq_of_same_members v f (law.2 j kj f hf fj)
  subst v
  exact ⟨k,hk,kv⟩

/-- Reserve slot zero for the first predictor. A single diagonal now
works pointwise for that predictor and eventually for every possible
envelope in the countable hull. -/
theoremₛ hull_bound (hw : M.IsOmega ω) (space : M.IsFunctionSpace pairs W ω ω)
    (count : M.CardinalLessOrEqual pairs N ω) (hg : M.mem g W) :
    ∃ h, M.mem h W ∧ Lt_d M g h ∧ EventuallyBounds M ω W N h := by
  obtain_dep ⟨F,fn,first,each⟩ := slot_sequence Z hw count hg
  have ord := hw.isOrdinal kp
  obtain_dep ⟨h,hh,window⟩ := diagonal Z hw (full Z hw space) fn
    (fun _ f jf => (space f).mp (fn.output_mem_of_pairMember jf))
  refine ⟨h,hh,?_,?_⟩
  · obtain_dep ⟨o,empty,ho⟩ := hw.1.1
    have ov := first o ho empty
    intro i x y ix iy
    refine window i y iy o g x ?_ ov ix
    rcases ord.wellOrder.linear.compare o ho i ((space g).mp hg |>.input_mem_of_pairMember ix) with e | oi | io
    · exact .inr e
    · exact .inl oi
    exact (empty i io).elim
  intro f hf fn'
  obtain_dep ⟨k,hk,kv⟩ := each f hf fn'
  exact ⟨k,hk,fun i _ ki x y ix iy => window i y iy k f x (.inl ki) kv ix⟩

theoremₛ combine (hw : M.IsOmega ω) (space : M.IsFunctionSpace pairs W ω ω)
    (hh : M.mem h W) (hg : M.mem g W) (gh : Lt_d M g h)
    (hf : M.mem f W) (agree : Agrees_d M l g f)
    {v} (hv : M.mem v W) (tail : Tail_d M ω l f v)
    (hl : M.mem l ω) (nl : M.mem n l)
    (major : ∀ i, M.mem i ω → M.mem n i → ∀ x y,
      Entry_d M i x v → Entry_d M i y h → M.mem x y) : Lt_d M f h := by
  intro i x y ix iy
  have hi := ((space h).mp hh).input_mem_of_pairMember iy
  by_cases il : M.mem i l
  · obtain_dep ⟨a,_,ia⟩ := ((space g).mp hg).2.2 i hi
    exact ((space f).mp hf).1.2 i a x (agree i il a ia) ix ▸ gh i a y ia iy
  have ord := hw.isOrdinal kp
  obtain_dep ⟨z,_,iz⟩ := ((space v).mp hv).2.2 i hi
  have le : M.mem l i ∨ ∀ t, M.mem t l ↔ M.mem t i := by
    rcases ord.wellOrder.linear.compare l hl i hi with eq | li | lt
    · exact .inr eq
    · exact .inl li
    exact (il lt).elim
  have ni := le.elim (fun li => (ord.mem hi).transitive l li n nl) (fun eq => (eq n).mp nl)
  exact (ord.mem (((space h).mp hh).output_mem_of_pairMember iy)).transitive z
    (major i hi ni z y iz iy) x (tail i hi le x z ix iz)

end Bounding
end InfinitaryCombinatorics.CountableSupport
