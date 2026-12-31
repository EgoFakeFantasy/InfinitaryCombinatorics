import PredictionPositive
import PredictionRandom

/-! The countable chain condition and local preservation on actual positive suborders and their guardrail codes. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Guardrail.Prediction
open Matrix Submatrix
open YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ κ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs
local_alias "ord" => M.IsOrdinal
local_alias "order" => Cond_order_d M
local_alias "cmp" => Cmp_d M
variable {Ω : M.Domain → Prop}
local_alias "cut" => fun a => M.mem a B ∧ Ω a
local_alias "small" => extension_l M zf B R B (fun a => M.mem a B ∧ Ω a)
local_alias "large" => extension_l M zf D V D Ω

variable {A' B' R' V' C' D' P' Q' S' T' F' G' X' Y' N' : M.Domain}
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs
open FilterZF Stem.Limit
local_alias "mark" => Bounding.Mark_d M
local_alias "key" => Matrix.Triple_d M
local_alias "word" => Stem.Sequence pairs
open Escape
local_alias "says" => Escape.Says_d M
open DiagramCodes InternalRelation
open CantorMass
theoremₛ positive_preorder (pos : PositiveFamily_d pairs w T I V) :
    Preord_d M I V ∧ Top_d (M := M) I V T := by
  have law := pos.2.2.2.1
  refine ⟨⟨fun x hx => (law x hx x hx).mpr (fun _ h => h),?_⟩,pos.2.1,
    fun x hx => (law x hx T pos.2.1).mpr (pos.2.2.1 x hx).1.1⟩
  intro x y z hx hy hz xy yz
  exact (law x hx z hz).mpr fun i hi => (law y hy z hz).mp yz i ((law x hx y hy).mp xy i hi)

theoremₛ positive_ccc (hw : M.IsOmega w) (pos : PositiveFamily_d pairs w T I V) :
    Ccc_d M pairs w I V I := by
  intro L ant
  have sub : M.MemberSubset L I := fun x hx => (ant.1 x hx).1
  have law := pos.2.2.2.1
  apply CantorMass.ccc Z hw pos.1 (fun X hx => (pos.2.2.1 X (sub X hx)).1)
  refine ⟨fun X hx => (pos.2.2.1 X (sub X hx)).2,?_⟩
  intro X hx Y hy ne U meet
  apply Classical.byContradiction
  intro big
  have hu := pos.2.2.2.2 X (sub X hx) Y (sub Y hy) U meet big
  have eq := ant.2 X Y hx hy ⟨U,⟨hu,nz Z hu,(law U hu X (sub X hx)).mpr
    (fun x h => ((meet x).mp h).1)⟩,(law U hu Y (sub Y hy)).mpr (fun x h => ((meet x).mp h).2)⟩
  exact ne (fun _ => eq ▸ Iff.rfl)

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate FamilyLaw_d / familyLaw_m () in M using I₀ :=
  ⟪∀ w T I V, Formula.satisfies_isOmega_iff(w) → PositiveFamily_d(w,T,I,V) →
    preord_sat_l(I,V) ∧ top_sat_l(I,V,T) ∧ ccc_sat_l(w,I,V,I) ∧
    ∀ P Q o A f, Small.coded_sat_l(P,Q,o,A,I,V,T,f) →
      Measured_d(w,P,Q) ∧ ∀ κ h B, Submatrix.target_sat_l(w,κ) →
        Formula.satisfies_isFunctionFromTo_iff(h,w,w) → Widths_d(w,h,B) → Good_d(w,κ,B,P,Q)⟫

noncomputable def familyLaw : Sentence := ⟨familyLaw_m,familyLaw_m_freeClosed⟩

theoremₛ derives_familyLaw : Derives ZFC familyLaw := by
  apply Values.derive_on_countable_grounds
  intro N C _ _ η
  apply (familyLaw_sat_l (pairing C) C.1 η).mpr
  intro w T I V hw pos
  obtain ⟨pre,top'⟩ := positive_preorder C pos
  refine ⟨pre,top',positive_ccc C hw pos,?_⟩
  intro P Q o A f pr
  have data := measured_pullback C hw pos pr
  exact ⟨data,fun _ _ _ t fh width => measured_good C hw t (Small.preorder C pr pre) data fh width⟩

end Guardrail.Prediction
end InfinitaryCombinatorics.CountableSupport
