import MixedTails
import MixedColumn
import MixedBounds

/-! Read the four bands in the final mixed extension. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Guardrail.Preliminary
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
variable {π ℓ ν₀ ν₁ ν₂ ν₃ θ₀ θ₁ θ₂ θ₃ θ₄ θ₅ θ₆ θ₇ : M.Domain}
open Bookkeeping
local_alias "key" => Matrix.Triple_d M
variable {P₀ R₀ T₀ B₀ A₀ Q₀ F₀ V₀ D₀ G₀ S₀ W₀ U₀ J₀ K₀ X₀ Y₀ L₀ H₀ N₀ E₀ : M.Domain}
open DiagramCodes Prediction

variable (row : Frame pairs w α μ ν θ ρ ℓ c N b π δ L P o Y A H W E T Q B J g R t K Q₀ L₀ S F G)
include row
variable (hd : ent π D F) (hv : ent π V G)
    (gen : Generic_d M D V D Ω) (ez : (large).Models ZFC)
    (e : M.Domain → (large).Domain) (chk : ∀ a s, Check_d M b a s → Qval_d M D V D Ω s (e a))
    (full : ∀ a y, y ∈ e a ↔ ∃ z, M.mem z a ∧ e z = y)
    (inj : Function.Injective e)
include hd hv gen chk full inj ez
local_alias "op" => kpair_interpretation_l (large) (And.left ez)
  (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l ez)))

/-- All four bounds and both lengths of each tail hold for the very
same extension. The two lengths are consumed separately by the hulls. -/
theoremₛ Frame.bands (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (lvl : Levels_d pairs w α μ ν θ₂ θ θ₄ ρ θ₆ ℓ)
    {c₁ j₁ : M.Domain} (tag' : KPair_d M c₁ c j₁)
    (part : RandomCode.Partition_d pairs w j₁) (layout' : Layout_d pairs w N c₁ h) :
    Band_d (op) difference (e w) (e N) (e N) (e α) (e μ) (e ν) ∧
    Band_d (op) domination (e w) (e N) (e N) (e ν) (e θ₂) (e θ) ∧
    Band_d (op) avoidance (e c₁) (e N) (e w) (e θ) (e θ₄) (e ρ) ∧
    Band_d (op) localization (e h) (e N) (e N) (e ρ) (e θ₆) (e ℓ) := by
  obtain ⟨hw,nxt,m,v,a,t,d,r,z,_,_,wl⟩ := lvl
  have ma := nxt.1.transitive.memberSubset ((nxt.2 μ m.1.1.1).mpr (reflexive_size Z μ))
  have va : M.MemberSubset ν α := fun i hi => ma i (m.1.1.1.transitive ν m.2.2.1 i hi)
  have aa : M.MemberSubset θ₂ α := fun i hi => va i (v.1.1.1.transitive θ₂ v.2.2.1 i hi)
  have ta : M.MemberSubset θ α := fun i hi => aa i (a.1.1.1.transitive θ a.2.2.1 i hi)
  have da : M.MemberSubset θ₄ α := fun i hi => ta i (t.1.1.1.transitive θ₄ t.2.2.1 i hi)
  have ra : M.MemberSubset ρ α := fun i hi => da i (d.1.1.1.transitive ρ d.2.2.1 i hi)
  have za : M.MemberSubset θ₆ α := fun i hi => ra i (r.1.1.1.transitive θ₆ r.2.2.1 i hi)
  have wz := z.1.1.1.transitive ℓ z.2.2.1 w wl
  have wr := r.1.1.1.transitive θ₆ r.2.2.1 w wz
  have wd := d.1.1.1.transitive ρ d.2.2.1 w wr
  have wt := t.1.1.1.transitive θ₄ t.2.2.1 w wd
  have wa := a.1.1.1.transitive θ a.2.2.1 w wt
  have wv := v.1.1.1.transitive θ₂ v.2.2.1 w wa
  obtain ⟨nat,rect,_,fh',grow'⟩ := image_layout Z ez e inj full layout'
  have tag := image_kpair_l e full tag'
  have alpha := RandomCode.image_alphabet Z ez e inj full hw nat row.alpha
  have part' := RandomCode.image_partition Z ez e inj full part
  obtain_dep ⟨P₁,power⟩ := ZF.exists_powerSet (ZFC.models_zf_l ez) (e w)
  have ord' {x} (ox : ord x) := image_ordinal_l e inj full Z.1
    (internal_foundation_l (row.sys.stages _ _ _ hd hv).order zf gen) ox
  obtain ⟨bd,bb,br,bl⟩ := Frame.bounds Z row hd hv gen ez e chk full inj (J₁ := e j₁)
    nat power fh' grow'
  refine ⟨band ez (presents_difference ez rect) (ord' v.1.1.1) bd
    (Frame.long_tail Z row hd hv gen ez e chk full inj enum onto)
    (Frame.short_tail Z row hd hv gen ez e chk full inj),?_,?_,?_⟩
  · exact band ez (presents_domination ez nat rect) (ord' t.1.1.1) bb
      (Frame.dom_tail Z row hd hv gen ez e chk full inj va ⟨v.1,wv⟩ row.scale.tv)
      (Frame.dom_tail Z row hd hv gen ez e chk full inj aa ⟨a.1,wa⟩ a.2.2.1)
  · exact band ez (null_incidence ez nat rect power tag alpha part') (ord' r.1.1.1)
      ((null_codes ez nat power alpha part').2.dual.below ez (ord' r.1.1.1) br)
      (Frame.null_tail Z row hd hv gen ez e chk full inj enum onto ta ⟨t.1,wt⟩ row.scale.rt power)
      (Frame.null_tail Z row hd hv gen ez e chk full inj enum onto da ⟨d.1,wd⟩ d.2.2.1 power)
  · exact band ez (presents_local ez nat rect fh') (ord' row.scale.il.1.1) bl
      (Frame.loc_tail Z row hd hv gen ez e chk full inj enum onto ra ⟨r.1,wr⟩ row.scale.lr layout'.2.2.2.1)
      (Frame.loc_tail Z row hd hv gen ez e chk full inj enum onto za ⟨z.1,wz⟩ z.2.2.1 layout'.2.2.2.1)

end Guardrail.Preliminary
end InfinitaryCombinatorics.CountableSupport
