import Formalizations.UniversalNull.StageRead
import Formalizations.UniversalNull.MergeModulus
import Formalizations.UniversalNull.BitImage

/-! Truth of an old packed clopen in any extension is witnessed by a pair of old clopen factors. -/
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
open RandomInput Prefix
variable (random : Full_d pairs w P D V)
    {M' : Structure.{u}} (Z' : M'.Models ZFC) (ι : M.Domain → M'.Domain)
    (inj : Function.Injective ι) (all : ∀ x y, M'.mem y (ι x) ↔ ∃ t, M.mem t x ∧ ι t = y)
    (nat : M'.IsOmega (ι w)) {P' x' r' : M'.Domain} (py' : M'.IsPowerSetOf P' (ι w))
local_alias "tar" => kpair_interpretation_l M' Z'.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l Z')))
local_alias "mem" => image_member_l ι inj all
local_alias "traceAt" => fun K => InTree_d M' (ι w) (ι K) x'
variable {O' X' Y' C' I' V' U' y' z' : M'.Domain}
local_alias "edge" => image_entry_iff_l ι inj all (KP.exists_pair kp) Z'.1
local_alias "vert" => VerticalOpen_d M' (ι w) P' (ι P) (ι f) (ι g) (ι U) x' O'

include Z hw py Z' inj all in
theoremₛ old_approx (pt : M'.MemberSubset x' (ι w)) (hm : M.mem m w) :
    ∃ a, M.mem a P ∧ Agree_d M' (ι m) x' (ι a) := by
  obtainₛ P',p' := ⟪𝒫(ι w)⟫
  have dense := ((checked_law Z Z' ι inj all hw py).2 P' p').1
  obtain_dep ⟨u,hu,ag⟩ := dense.2 x' ((p' x').mpr pt) _ ((mem).mpr hm)
  obtain_dep ⟨a,ha,rfl⟩ := (all P u).mp hu
  exact ⟨a,ha,ag⟩

variable (split : BitSplit_d pairs w f g)
    (rx : BitRead_d M' (ι w) (ι f) z' x') (ry : BitRead_d M' (ι w) (ι g) z' y')
include hw py Z' inj all split rx ry

omit py in
theoremₛ packed_modulus (hn : M.mem n w) :
    ∃ m, M.mem m w ∧ ∀ t a b, BitRead_d M w f t a → BitRead_d M w g t b →
      Agree_d M' (ι m) x' (ι a) → Agree_d M' (ι m) y' (ι b) → Agree_d M' (ι n) z' (ι t) := by
  obtain_dep ⟨m,hm,bound⟩ := merge_bound Z hw split hn
  refine ⟨m,hm,?_⟩
  intro t a b ax ay xa yb
  refine merge_agreement ?_ rx ry (image_bit Z Z' ι inj all ax) (image_bit Z Z' ι inj all ay) xa yb
  intro k hk
  obtain_dep ⟨j,hj,rfl⟩ := (all n k).mp hk
  obtain_dep ⟨i,hi,ij⟩ := bound j hj
  exact ⟨ι i,(mem).mpr hi,ij.imp (edge _ _ _).mp (edge _ _ _).mp⟩

theoremₛ packed_tree (cl : Clopen_d M w P U) :
    InTree_d M' (ι w) (ι U) z' ↔ ∃ A X, RectBelow_d M w P f g U A X ∧
      InTree_d M' (ι w) (ι A) x' ∧ InTree_d M' (ι w) (ι X) y' := by
  constructor
  · intro hz
    obtain_dep ⟨n,hn,dec⟩ := cl.2
    obtain_dep ⟨v,hv,zv⟩ := hz _ ((mem).mpr hn)
    obtain_dep ⟨u,hu,rfl⟩ := (all U _).mp hv
    obtain_dep ⟨m,hm,mod⟩ := packed_modulus Z hw Z' ι inj all split rx ry hn
    obtain_dep ⟨a,_,xa⟩ := old_approx Z hw py Z' ι inj all rx.1 hm
    obtain_dep ⟨b,_,yb⟩ := old_approx Z hw py Z' ι inj all ry.1 hm
    obtain_dep ⟨A,ca⟩ := tube Z P m a
    obtain_dep ⟨X,cx⟩ := tube Z P m b
    have follows {s' : M'.Domain} {s L : M.Domain} (pt : M'.MemberSubset s' (ι w))
        (ag : Agree_d M' (ι m) s' (ι s)) (cyl : Tube_d M P m s L) :
        InTree_d M' (ι w) (ι L) s' := by
      intro k hk
      obtain_dep ⟨j,hj,rfl⟩ := (all w _).mp hk
      obtain_dep ⟨l,hl,jl,ml⟩ := join_nat Z hw hj hm
      obtain_dep ⟨d,hd,sd⟩ := old_approx Z hw py Z' ι inj all pt hl
      have eq := (old_agree ι inj all).mp (link (CantorMass.flip ag)
        (trim ((image_subset_iff_l ι inj all).mpr ml) sd))
      exact ⟨ι d,(mem).mpr ((cyl _).mpr ⟨hd,eq⟩),trim ((image_subset_iff_l ι inj all).mpr jl) sd⟩
    refine ⟨A,X,⟨clopen_tube hm ca,clopen_tube hm cx,?_⟩,follows rx.1 xa ca,follows ry.1 yb cx⟩
    intro t ht i hi j hj ax ay
    have zt := mod t i j ax ay (link xa ((old_agree ι inj all).mpr ((ca i).mp hi).2))
      (link yb ((old_agree ι inj all).mpr ((cx j).mp hj).2))
    exact dec u hu t ht ((old_agree ι inj all).mp (link (CantorMass.flip zv) zt))
  rintro ⟨A,X,rect,ax,ay⟩ k hk
  obtain_dep ⟨n,hn,rfl⟩ := (all w k).mp hk
  obtain_dep ⟨m,hm,mod⟩ := packed_modulus Z hw Z' ι inj all split rx ry hn
  obtain_dep ⟨v,hv,xv⟩ := ax _ ((mem).mpr hm)
  obtain_dep ⟨u,hu,yu⟩ := ay _ ((mem).mpr hm)
  obtain_dep ⟨a,ha,rfl⟩ := (all _ _).mp hv
  obtain_dep ⟨b,hb,rfl⟩ := (all _ _).mp hu
  obtain_dep ⟨t,tw,ta,tb⟩ := merge_bits Z split ((py a).mp (rect.1.1 a ha))
    ((py b).mp (rect.2.1.1 b hb))
  exact ⟨ι t,(mem).mpr (rect.2.2 t ((py _).mpr tw) a ha b hb ta tb),mod _ _ _ ta tb xv yu⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
