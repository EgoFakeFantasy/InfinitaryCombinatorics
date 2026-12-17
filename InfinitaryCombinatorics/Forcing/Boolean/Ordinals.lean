import InfinitaryCombinatorics.Forcing.Boolean.Naturals
import YesMetaZFC.SetTheory.KP.Natural

/-! The checked ordinal is an internal ordinal, even at points with
nonstandard naturals. For arbitrary internal predecessors use the
bounded quantifier rule, never an external enumeration of the quotient. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
variable {B : Type} [CompleteBooleanAlgebra B]

open Cardinal

def ordName (o : Ordinal.{0}) : Name B := Name.check o.toPSet

def predecessors (o : Ordinal.{0}) (i : o.ToType) : Name B := ordName i.toOrd.val

theorem ord_family (o : Ordinal.{0}) :
    ordName (B := B) o = family (predecessors o) := by
  rw [ordName,Ordinal.toPSet,Name.check]
  rfl

theorem Point.ord_injective (U : Point B) : Function.Injective (fun o => U.proj (ordName o)) := by
  intro a b e
  have h : Name.eqv (B := B) (ordName a) (ordName b) ≠ ⊥ := by
    intro h
    exact U.bot (h ▸ (U.eq _ _).mp e)
  simpa only [Ordinal.rank_toPSet] using PSet.rank_congr (Name.check_sound _ _ h)

theorem Point.ord_mem (U : Point B) {a b : Ordinal.{0}} (h : a < b) :
    U.model.mem (U.proj (ordName a)) (U.proj (ordName b)) := by
  rw [ord_family b]
  simpa [predecessors,Ordinal.ToType.toOrd] using
    U.in_family (predecessors b) (Ordinal.ToType.mk ⟨a,h⟩)

theorem Point.ordinal (U : Point B) (o : Ordinal.{0}) :
    U.model.IsOrdinal (U.proj (ordName o)) := by
  induction o using WellFoundedLT.induction generalizing U with
  | ind o ih =>
    have kp := ZF.modelsKP (ZFC.models_zf_l U.models_zfc)
    apply KP.ordinal_of_transitive_l kp
    · have r := Reads.allOf (B := B) (predecessors o)
        (p := fun x => ⨅ a, Name.mem a x ⇨ Name.mem a (ordName o))
        (R := fun V x => V.model.MemberSubset x (V.proj (ordName o)))
        (fun x V => (V.subset _ _).symm)
      intro y hy a ha
      rw [ord_family] at hy
      refine (r U).mp (U.mono U.top (le_iInf fun i => ?_)) y hy a ha
      refine le_iInf fun x => le_himp_iff.mpr ?_
      rw [predecessors,ord_family,mem_family,top_inf_eq]
      refine iSup_le fun j => le_of_points fun V hv => ?_
      rw [← V.mem, (V.eq _ _).mpr hv]
      exact V.ord_mem (lt_trans j.toOrd.prop i.toOrd.prop)
    · let p (x : Name B) := value (args x x) (KP.ord0_m (.bound 0))
      have r := Reads.allOf (B := B) (predecessors o) (p := p) (R := fun V x => V.model.IsOrdinal x) (by
        intro x V
        unfold p
        rw [← V.truth, KP.ord0_sat_l (ZF.modelsKP (ZFC.models_zf_l V.models_zfc))]
        rfl)
      rw [ord_family]
      apply (r U).mp
      refine U.mono U.top (le_iInf fun i => le_of_points fun V _ => ?_)
      unfold p
      rw [← V.truth, KP.ord0_sat_l (ZF.modelsKP (ZFC.models_zf_l V.models_zfc))]
      exact ih _ i.toOrd.prop V

/-- A definable property on all smaller checked ordinals extends to all
internal members, including mixtures indexed by an unbounded antichain. -/
theorem Point.all_smaller (U : Point B) {κ : Cardinal} {p : Name B → B}
    {R : (V : Point B) → V.model.Domain → Prop}
    (read : ∀ x, Reads (p x) (fun V => R V (V.proj x)))
    (h : ∀ (V : Point B) (J : Type) (g : J → Name B), #J < κ → R V (V.proj (family g))) :
    ∀ a, U.model.mem a (U.proj (ordName κ.ord)) → R U a := by
  rw [ord_family]
  apply (Reads.allOf _ (p := p) (R := R) read U).mp
  refine U.mono U.top (le_iInf fun i => le_of_points fun V _ => (read _ V).mpr ?_)
  change R V (V.proj (ordName i.toOrd.val))
  rw [ord_family]
  exact h V _ _ ((mk_toType _).trans_lt (lt_ord.mp i.toOrd.prop))

end InfinitaryCombinatorics.Forcing.Boolean
