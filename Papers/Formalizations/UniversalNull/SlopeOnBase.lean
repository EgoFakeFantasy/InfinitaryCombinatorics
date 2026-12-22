import Formalizations.UniversalNull.WeakDisintegration
import Formalizations.UniversalNull.SlopeRange
import Formalizations.UniversalNull.StateDigits

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P Q f g h x y u v a b i j m n r s t X Y A B V T : M.Domain}
variable {R D k l p q c d A₀ N O C E F G H I J K L S U W z o : M.Domain}
variable {X₀ X₁ Y₀ Y₁ E₀ E₁ W₀ W₁ V₀ V₁ T₀ T₁ u₀ u₁ a₀ a₁ b₀ b₁ c₀ c₁ n₀ n₁ : M.Domain}
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "fn" => M.IsSetFunctionFromTo pairs
open YesMetaZFC.SetTheory.Internal
variable {μ ν ξ η α β γ δ ρ σ τ E₂ X₂ Y₂ K₀ K₁ K₂ A₁ A₂ : M.Domain}
variable {e e₀ e₁ d₀ d₁ t₀ t₁ s₀ s₁ p₀ p₁ q₀ q₁ r₀ r₁ : M.Domain}
variable (hw : M.IsOmega w) (py : pow P w)
open Forest Insertion
variable (od : Cond_order_d M D V D) (oc : Cond_order_d M C S C)
    (pr : Projection_d pairs C S D V f)
    {Ω : M.Domain → Prop} (gen : Generic_d M D V D Ω)
open Samples Samples.Pricing
variable (hb : M.mem b D) (top : ∀ p, M.mem p D → ent p b V)
local_alias "atD" => extension_l M zf D V D
local_alias "interp" => fun {N₁ : Structure.{u}} (zz : N₁.Models ZFC) =>
  kpair_interpretation_l N₁ zz.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l zz)))
local_alias "valD" => Qval_d M D V D
local_alias "ezD" => preserves_zfc_l od Z
local_alias "chkD" => fun Ω (e : M.Domain → (atD Ω).Domain) =>
  ∀ x s, Check_d M b x s → Qval_d M D V D Ω s (e x)
open Samples.Disintegration Samples.Average Birth Samples.Mesh
variable {Γ H' A' B' U' T' K' : M.Domain}
variable (reg : Regular_d M D V B S z)
    (alg : BooleanZF.Cba_d pairs B S z) (big : BooleanZF.Cba_d pairs A R o)
    (emb : BooleanZF.Cbh_d pairs B S z A R o L)
    (mono : ∀ Y W y, ent Y y L → ent W y L → Y = W)
    (pg : Probability_d pairs w B S z g)
    (exh : Exhaustive_d pairs w B S z g) (ch : Charge_d pairs w A R o f)
    (margin : ∀ Y y r s, ent Y y L → ent Y r g → ent y s f → ValueEq_d M r s)
    (pan : Panel_d pairs A R o J F) (tr : Trials_d pairs w J I H)
    (ultra : FilterZF.Maximal_d (ℳ := M) I H)
    (exhaust : Exhaust_d pairs w B S z L H F)
    (live : ∀ Y y, Y ≠ z → ent Y y L → ∃ n, M.mem n w ∧ Frequent_d pairs H F n y)
    (source : ∀ x, ChargeHit_d M f x → ∃ n, M.mem n w ∧ Frequent_d pairs H F n x)
variable (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (good : ∀ j, M.mem j J → ∀ x, Samples.Vote_d M F x j → ChargeHit_d M f x)
    (factors : ∀ x r, M.mem x A → Factor_d pairs w B z L A R f x r → Balanced_d pairs w B z L H F x r)
variable (prof : Profile_d pairs w J h)
    (tab : Table_d M w A B T) (digits : StateDigits Z od b t w A T)
    (col : Column_d pairs w J G T x h)
    (pg' : Panel_d pairs B S z J G)
    (lift : ∀ j, M.mem j J → ∀ Y y, ent Y y L →
      (Samples.Vote_d M G Y j ↔ Samples.Vote_d M F y j))

include alg big emb pan tr prof in
theoremₛ slope_base_union (n : Mesh Z hw) (xx : ent X x L) (yy : ent Y y L) (aa : ent W a L)
    (dis : BooleanZF.Meet_d pairs B S X Y z) (add : BooleanZF.Join_d pairs B S X Y W)
    (lx : SlopeBase_d pairs h H F n.val c x) (ly : SlopeBase_d pairs h H F n.val c y) :
    SlopeBase_d pairs h H F n.val c a := by
  obtain_dep ⟨U,uh,low⟩ := lx
  obtain_dep ⟨V,vh,high⟩ := ly
  obtain_dep ⟨K,kh,ku,kv⟩ := tr.2.1.2.2.2 _ _ uh vh
  refine ⟨K,kh,?_⟩
  intro D dk T sa
  obtain_dep ⟨dj,fd,_⟩ := tr.1 _ (tr.2.1.1 _ kh _ dk)
  obtain_dep ⟨P,sx⟩ := slice_exists Z F x D
  obtain_dep ⟨Q,sy⟩ := slice_exists Z F y D
  obtain ⟨sep,un⟩ := split_slices Z alg big emb pan xx yy aa dis add dj sx sy sa
  exact slope_union Z hw prof n (fun i h => dj i (slice_sub sx i h))
    (fun i h => dj i (slice_sub sy i h)) (fun i h => dj i (slice_sub sa i h))
    (slice_fin Z fd sx) (slice_fin Z fd sy) (slice_fin Z fd sa) sep un
    (low _ (ku _ dk) _ sx) (high _ (kv _ dk) _ sy)

include pg' lift col in
theoremₛ constant_on_mark (n k : Mesh Z hw) (mark : Mark_d M T x n.val k.val W)
    (wb : M.mem W B) (yw : ent Y W S) (yy : ent Y y L) (j : M.Domain) (hj : M.mem j J)
    (yes : Samples.Vote_d M F y j) : term Z col.1 n hj = k := by
  obtain_dep ⟨U,ju,yu⟩ := (lift _ hj _ _ yy).mpr yes
  obtain_dep ⟨_,_,_,st⟩ := pg'
  have hu := (st _ _ ju).2.1 _ yu _ wb yw
  have rd := reading_at Z col hj ju
  apply Mesh.ext
  exact digit_at (voter_real Z col.1 hj) ((rd.2 _ n.mem _ k.mem).mpr ⟨W,hu,mark⟩)

include tr ultra col pg' lift in
theoremₛ slope_from_mark (n k : Mesh Z hw) (mark : Mark_d M T x n.val k.val W)
    (wb : M.mem W B) (yw : ent Y W S) (yy : ent Y y L)
    (seen : ∀ V, M.mem V H → ∃ D, M.mem D V ∧ ∃ U, Slice_d M F y D U ∧
      ∃ X, Slice_d M F x U X ∧ Band_d pairs n.val k.val U X) :
    SlopeBase_d pairs h H F n.val x y := by
  let l := n.val
  obtainₛ P,pw := ⟪𝒫(I)⟫
  obtainₛ U,cut := ⟪D ∈ I | ∀ Y, slice_sat_l(F,y,D,Y) → slopeRange_sat_l(h,F,l,x,Y)⟫ using pairs
  obtainₛ V,comp := ⟪D ∈ I | D ∉ U⟫
  have ui : M.MemberSubset U I := fun d h => ((cut d).mp h).1
  rcases FilterZF.maximal_decides_d kp pw ultra ui comp with uh|vh
  · exact ⟨U,uh,fun D hd => ((cut D).mp hd).2⟩
  obtain_dep ⟨D,dv,Q,sq,X,sx,band⟩ := seen _ vh
  obtain ⟨di,nu⟩ := (comp D).mp dv
  obtain_dep ⟨dj,fd,_⟩ := tr.1 _ di
  apply False.elim
  apply nu
  refine (cut D).mpr ⟨di,?_⟩
  intro Y sy
  obtain rfl := slice_unique Z sy sq
  exact slope_on_cell Z hw col.1 n k (fun j hj => dj _ (slice_sub sq j hj))
    (slice_fin Z fd sq) (fun j hj => constant_on_mark Z hw col pg' lift n k mark wb yw yy j _
      ((sq _).mp hj).2) sx band

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
