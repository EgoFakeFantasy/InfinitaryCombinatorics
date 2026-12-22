import Formalizations.UniversalNull.TraceReached
import Formalizations.UniversalNull.StageRefinement

/-! Depth comparisons are read in the common truncation, for arbitrary final points. -/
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
variable {Ω : M.Domain → Prop}
variable (prep : Prepared pairs w a B R D S) (gen : Generic_d M B R B Ω)
local_alias "target" => extension_l M (ZFC.models_zf_l Z) B R B Ω
local_alias "loc" => extension_l M (ZFC.models_zf_l Z) e V e (fun p => M.mem p e ∧ Ω p)
variable (gb : Ω b) (ι : M.Domain → (target).Domain)
variable (chk : ∀ x t, Check_d M b x t → Qval_d M B R B Ω t (ι x))
variable (full : ∀ x y, (target).mem y (ι x) ↔ ∃ i, M.mem i x ∧ ι i = y)
variable (inj : Function.Injective ι)
local_alias "ez" => preserves_zfc_l prep.sys.order Z gen
open RandomInput

include Z in
theoremₛ name_answers {Γ : M.Domain → Prop}
    (ord : Cond_order_d M e V e) (generic : Generic_d M e V e Γ)
    (hp : Γ p) (j : M.Domain → (extension_l M zf e V e Γ).Domain)
    (checks : ∀ x t, Check_d M p x t → Qval_d M e V e Γ t (j x))
    (all : ∀ x y, y ∈ j x ↔ ∃ i, M.mem i x ∧ j i = y)
    (w : M.Domain) (Y : (extension_l M zf e V e Γ).Domain) :
    ∃ F, ∀ i n, M.mem i w → M.mem n w →
      (Entry_d (extension_l M zf e V e Γ) (j i) (j n) Y ↔ ∃ r, Γ r ∧ Answer_d M F i n r) := by
  have z' := preserves_zfc_l ord Z generic
  obtainₛ I,pr := ⟪w × w⟫ using pairs
  obtain_dep ⟨t,_,val⟩ := value_name_l (M := M) (B := e) (R := V) (z := e) (U := Γ) Y
  obtain_dep ⟨F,_,_,meaning⟩ := RowQuotient.name_bits Z ord I p t
  refine ⟨F,?_⟩
  intro i n hi hn
  obtain_dep ⟨v,vp⟩ := (pairs).total i n
  have read := (meaning Γ generic hp j checks Y val v ((pr v).mpr ⟨i,hi,n,hn,vp⟩)).1
  constructor
  · rintro ⟨u,up,uy⟩
    obtain_dep ⟨r,gr,vr⟩ := read.mp ((kpair_unique_l _ z'.1 up (image_kpair_l j all vp)) ▸ uy)
    exact ⟨r,gr,v,vp,vr⟩
  rintro ⟨r,gr,u,up,ur⟩
  exact ⟨j v,image_kpair_l j all vp,read.mpr ⟨r,gr,(pairs).unique up vp ▸ ur⟩⟩

include prep gen gb chk full inj in
theoremₛ read_depth (he : M.mem e D) (hit : ∃ p, M.mem p e ∧ Ω p)
    (keys : HasKeys M a w T I) (ha : M.mem α a)
    {x Y : (target).Domain} (sub : (target).MemberSubset x (ι w))
    (xrow : ∀ i, M.mem i w → ((target).mem (ι i) x ↔ ∃ p, (M.mem p e ∧ Ω p) ∧ ent i p K))
    (yrow : ∀ v, M.mem v I → ((target).mem (ι v) Y ↔ ∃ p, (M.mem p e ∧ Ω p) ∧ ent v p H)) :
    ∃ F, ∀ i n, M.mem i w → M.mem n w →
      (Reached_d (target) (ι w) (ι T) Y (ι α) (ι i) (ι n) x ↔
        ∃ r, (M.mem r e ∧ Ω r) ∧ Answer_d M F i n r) := by
  obtain_dep ⟨p,hp,gp⟩ := hit
  obtainₛ V,gr,rel := ⟪x,y ∈ e | entry_sat_l(x,y,R)⟫ using pairs
  obtain_dep ⟨g,j,m,checks,all,one,all',one',comm,X,_,mx⟩ :=
    subset_at_stage Z prep gen gb ι chk full sub he rel hp gp xrow
  have ord := prep.sys.restricted_order Z he rel
  have z' := preserves_zfc_l ord Z g
  have hj : M.mem p e ∧ Ω p := ⟨hp,gp⟩
  obtain_dep ⟨A,_,read⟩ := evaluate_rows Z ord g hj j checks all one I H
  have same v (hv : (target).mem v (ι I)) : (target).mem v Y ↔ (target).mem v (m A) := by
    obtain_dep ⟨t,ht,rfl⟩ := (full I v).mp hv
    rw [yrow t ht,← read t ht,← comm]
    exact (image_member_l m one' all').symm
  let W := j w
  let B₀ := j T
  let β := j α
  obtainₛ L,_rel,law := ⟪i,n ∈ W | reached_sat_l(W,B₀,A,β,i,n,X)⟫ using (pairing z')
  obtain_dep ⟨F,ans⟩ := name_answers Z ord g hj j checks all w L
  refine ⟨F,?_⟩
  intro i n hi hn
  refine (reached_congr (image_keys Z ez ι full keys)
    ((image_member_l ι inj full).mpr ha) ((image_member_l ι inj full).mpr hi)
    ((image_member_l ι inj full).mpr hn) same).trans ?_
  rw [← mx,← comm w,← comm T,← comm α,← comm i,← comm n,
    image_reached z' ez m one' all',← ans i n hi hn]
  exact ⟨fun h => (law _ _).mpr ⟨(all w _).mpr ⟨i,hi,rfl⟩,(all w _).mpr ⟨n,hn,rfl⟩,h⟩,fun h => ((law _ _).mp h).2.2⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
