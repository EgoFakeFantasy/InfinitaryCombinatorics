import PreliminaryBand
import ConeFour
import PreliminaryCover

/-! Recover all three ground indices from data in arbitrary generic extensions. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace DiagramCodes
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
open InternalRelation

theoremₛ carry_limit (O : order D V D) (gen : Generic_d M D V D Ω)
    (e : M.Domain → (large).Domain) (inj : Function.Injective e)
    (full : ∀ a y, y ∈ e a ↔ ∃ z, M.mem z a ∧ e z = y)
    (lim : M.IsLimitOrdinal α) : (large).IsLimitOrdinal (e α) := by
  obtain_dep ⟨i,hi⟩ := lim.2.1
  refine ⟨image_ordinal_l e inj full Z.1 (internal_foundation_l O zf gen) lim.1,
    ⟨e i,(image_member_l e inj full).mpr hi⟩,?_⟩
  intro j hj
  obtain ⟨k,hk,rfl⟩ := (full α j).mp hj
  obtain_dep ⟨t,ht,kt⟩ := lim.2.2 k hk
  exact ⟨e t,(image_member_l e inj full).mpr ht,(image_member_l e inj full).mpr kt⟩

def Throughout (ψ : BinarySchema 1) (b D V c N L α τ β : M.Domain) : Prop :=
  ∀ H, Generic_d M D V D H →
    let K := extension_l M zf D V D H
    ∀ e : M.Domain → K.Domain,
      (∀ i t, Check_d M b i t → Qval_d M D V D H t (e i)) →
      (∀ i x, x ∈ e i ↔ ∃ z, M.mem z i ∧ e z = x) → Function.Injective e →
      ∀ ez : K.Models ZFC, Band_d (pairing ez) ψ (e c) (e N) (e L) (e α) (e τ) (e β)

variable (enum : Nat → M.Domain) (surj : Function.Surjective enum)
    (O : order D V D) (hb : M.mem b D) (top : ∀ p, M.mem p D → ent p b V)
include enum surj O hb top

theoremₛ supply {ψ : BinarySchema 1} (hw : M.IsOmega w) (cc : Ccc_d M pairs w D V D)
    (sn : card N w) (sl : card L w) (a : M.IsRegularCardinal pairs α)
    (t : M.IsRegularCardinal pairs τ) (inf : M.IsInfiniteCardinal pairs w β)
    (ta : M.mem τ α) (bt : M.mem β τ) (all : Throughout Z ψ b D V c N L α τ β) :
    Preset_d pairs ψ w D V b c N L α τ β := by
  obtain_dep ⟨P,p⟩ := pool Z hb w N
  obtain_dep ⟨S,sub⟩ := subsets Z β P
  obtain_dep ⟨E,inc⟩ := inclusion Z S
  obtain_dep ⟨Q,qa⟩ := Cones.line Z α
  obtain_dep ⟨R,rt⟩ := Cones.line Z τ
  obtain ⟨pre,dir⟩ := directed_subsets Z hw inf sub inc
  obtain ⟨o₁,d₁⟩ := ordered_line Z a ta qa
  have escape : InAll Z (opposite ψ) b D V c L N α Q ∧
      InAll Z (opposite ψ) b D V c L N τ R := by
    constructor <;> intro H gen K e chk full inj ez
    · exact (band_escapes ez (carry_limit Z O gen e inj full a.isLimitOrdinal)
        (carry_limit Z O gen e inj full t.isLimitOrdinal) (image_line Z ez e inj full qa)
        (image_line Z ez e inj full rt) (all H gen e chk full inj ez)).1
    exact (band_escapes ez (carry_limit Z O gen e inj full a.isLimitOrdinal)
      (carry_limit Z O gen e inj full t.isLimitOrdinal) (image_line Z ez e inj full qa)
      (image_line Z ez e inj full rt) (all H gen e chk full inj ez)).2
  refine ⟨S,E,Q,R,sn,sl,⟨pre,dir,o₁,d₁,ordered_line Z t bt rt⟩,on_of Z enum surj O hb top ?_,
    on_of Z enum surj O hb top escape.1,on_of Z enum surj O hb top escape.2⟩
  intro H gen K e chk full inj ez
  obtain_dep ⟨X,Y,T,px,py,code,no,_⟩ := all H gen e chk full inj ez
  exact bound_cone Z O gen e chk full inj ez (at_top O hb top gen) hw cc sn p inf sub inc
    (presents_graph ez px py code) (below_iff.mpr no)

end DiagramCodes
end InfinitaryCombinatorics.CountableSupport
