import CenteredValue
import CantorSplitting

/-! Separate finitely many labels by one finite prefix length. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Centered
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j o α β δ γ κ τ σ θ ν ρ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M

open CantorMass

variable (M : Structure.{u}) in
private set_predicate Separate_d / separate_m (E p n) in M :=
  ⟪∃ i j x y, kpair_sat_l(p,i,j) ∧ entry_sat_l(i,x,E) ∧ entry_sat_l(j,y,E) ∧
    (CantorMass.agree_sat_l(n,x,y) → Formula.satisfies_extensionalEq_iff_eq(i,j))⟫

/-- One finite initial segment separates the real labels on an
internally finite subset of any set of size at most the continuum. -/
theoremₛ distinguish (hw : M.IsOmega w) (power : pow P w)
    (names : M.IsSetInjectionFromTo pairs E I P)
    (sub : M.MemberSubset A I) (small : fin A) :
    ∃ m, M.mem m w ∧ ∀ i j x y, M.mem i A → M.mem j A →
      ent i x E → ent j y E → CantorMass.Agree_d M m x y → i = j := by
  obtainₛ W,rect := ⟪A × A⟫ using pairs
  let ρ := (Definable.nilEnv w).push E
  let φ : BinarySchema 1 := {
    code := closedₛ separate_m (.bound 2) (.bound 1) .newest }
  have rel p n : φ.denote ρ p n ↔ Separate_d M E p n :=
    readₛ separate_sat_l M Z.1 ((ρ.push p).push n)
      (.bound 2) (.bound 1) .newest
  obtain_dep ⟨m,hm,good⟩ := finite_threshold Z hw
    (ZF.finite_product_l pairs zf hw small small rect) φ ρ (by
      intro p hp
      obtain_dep ⟨i,hi,j,hj,key⟩ := (rect p).mp hp
      obtain_dep ⟨x,hx,ix⟩ := names.1.2.2 i (sub i hi)
      obtain_dep ⟨y,hy,jy⟩ := names.1.2.2 j (sub j hj)
      apply Classical.byContradiction
      intro no
      have eq : i = j := by
        have agree : CantorMass.Agree_d M w x y := by
          intro n hn
          obtain_dep ⟨l,s,hl⟩ := hw.1.2 n hn
          apply Classical.byContradiction
          intro bad
          exact no ⟨l,hl,(rel p l).mpr ⟨i,j,x,y,key,ix,jy,fun a =>
            (bad (a n s.predecessor_mem)).elim⟩⟩
        have eq := same_on Z agree ((power x).mp hx) ((power y).mp hy)
        subst y
        exact names.2 i j x ix jy
      obtain_dep ⟨o,_,ho⟩ := hw.1.1
      exact no ⟨o,ho,(rel p o).mpr ⟨i,j,x,y,key,ix,jy,fun _ => eq⟩⟩)
  refine ⟨m,hm,?_⟩
  intro i j x y hi hj ix jy agree
  obtain_dep ⟨p,key⟩ := pairs.total i j
  obtain_dep ⟨n,_,nm,h⟩ := good p ((rect p).mpr ⟨i,hi,j,hj,key⟩)
  obtain_dep ⟨a,b,c,d,ab,ac,bd,sep⟩ := (rel p n).mp h
  obtain ⟨rfl,rfl⟩ := pairs.injective key ab
  have eq := names.1.1.2 i x c ix ac
  have eq' := names.1.1.2 j y d jy bd
  subst c d
  exact sep (trim (((hw.isOrdinal kp).mem hm).transitive.memberSubset nm) agree)

end Centered
end InfinitaryCombinatorics.CountableSupport
