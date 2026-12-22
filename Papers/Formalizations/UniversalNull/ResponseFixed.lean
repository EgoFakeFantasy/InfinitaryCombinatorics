import Formalizations.UniversalNull.ResponseLimit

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
open Support
variable (alg : BooleanZF.Cba_d pairs D V z)
local_alias "lte" => alg.order.trans
local_alias "reflD" => alg.order.refl
local_alias "nn" => fun x => M.mem x D ∧ x ≠ z
variable {Φ Ψ Λ : M.Domain}

theoremₛ response_iff (aut : Aut_d M D V z h)
    (fix : ∀ u, M.mem u U → ∀ Y, ent u Y Φ → ent Y Y h) (xy : ent x y h) :
    Response_d M V U Φ H i m x ↔ Response_d M V U Φ H i m y := by
  constructor
  · rintro ⟨u,hu,a,j,uj,xj⟩
    exact ⟨u,hu,a,j,uj,(aut.order x j y j xy (fix u hu j uj)).mp xj⟩
  rintro ⟨u,hu,a,j,uj,yj⟩
  exact ⟨u,hu,a,j,uj,(aut.order x j y j xy (fix u hu j uj)).mpr yj⟩

theoremₛ limited_moves (aut : Aut_d M D V z h)
    (fix : ∀ u, M.mem u U → ∀ Y, ent u Y Φ → ent Y Y h) (xy : ent X Y h)
    (lim : Limited_d M w D V z U Φ H i n X) :
    Limited_d M w D V z U Φ H i n Y := by
  rintro y hy ny yy ⟨m,hm,ans⟩
  obtain_dep ⟨x,ex⟩ := aut.onto y hy
  obtain_dep ⟨r,hr,nr,rx,j,hj,jn,read⟩ := lim x (aut.domain x y ex).1
    (fun h => ny ((aut.zero _ _ ex).mp h)) ((aut.order _ _ _ _ ex xy).mpr yy)
    ⟨m,hm,(response_iff aut fix ex).mpr ans⟩
  obtain_dep ⟨s,rs⟩ := aut.total r hr
  exact ⟨s,(aut.domain _ _ rs).2,fun e => nr ((aut.zero _ _ rs).mpr e),
    (aut.order _ _ _ _ rs ex).mp rx,j,hj,jn,(response_iff aut fix rs).mp read⟩

include alg in
theoremₛ limit_fixed (aut : Aut_d M D V z h)
    (fix : ∀ u, M.mem u U → ∀ Y, ent u Y Φ → ent Y Y h)
    (lim : LimitAt_d M w D V z U Φ H i n Y) : ent Y Y h := by
  obtain_dep ⟨k,ak,inv⟩ := aut_inverse_l zf aut
  obtain_dep ⟨s,ys⟩ := aut.total Y lim.1
  obtain_dep ⟨t,ty⟩ := aut.onto Y lim.1
  have sy := lim.2.2 s (aut.domain _ _ ys).2 (limited_moves aut fix ys lim.2.1)
  have ty' := lim.2.2 t (aut.domain _ _ ty).1 (limited_moves ak
    (fun u hu y uy => (inv y y).mpr (fix u hu y uy)) ((inv _ _).mpr ty) lim.2.1)
  exact (alg.order.antisymm s Y (aut.domain _ _ ys).2 lim.1 sy
    ((aut.order t Y Y s ty ys).mp ty')) ▸ ys

include alg in
theoremₛ preserve_bottom (bij : M.IsSetBijectionFromTo pairs h D D)
    (move : ∀ x y t s, ent x t h → ent y s h → (ent x y V ↔ ent t s V)) :
    Aut_d M D V z h := by
  refine aut_of_bij_l Z.1 (KP.exists_pair kp) bij move ?_
  intro x y xy
  have hx := bij.1.1.input_mem_of_pairMember xy
  have hy := bij.1.1.output_mem_of_pairMember xy
  constructor
  · intro eq
    subst x
    obtain_dep ⟨r,hr,rz⟩ := bij.2 _ alg.bot_mem
    exact alg.order.antisymm y z hy alg.bot_mem ((move _ _ _ _ xy rz).mp (alg.bot_le r hr))
      (alg.bot_le y hy)
  intro eq
  subst y
  obtain_dep ⟨r,hr,zr⟩ := bij.1.1.2.2 _ alg.bot_mem
  exact alg.order.antisymm x z hx alg.bot_mem ((move _ _ _ _ xy zr).mpr (alg.bot_le r hr))
    (alg.bot_le x hx)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
