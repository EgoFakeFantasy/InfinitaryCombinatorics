import Formalizations.UniversalNull.StepSection
import Formalizations.UniversalNull.StepSquare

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
variable {N₁ : Structure.{u}} (Z' : N₁.Models ZFC) (e : M.Domain → N₁.Domain)
    (inj : Function.Injective e) (full : ∀ q v, N₁.mem v (e q) ↔ ∃ x, M.mem x q ∧ e x = v)
    {P' Q' S' R' : N₁.Domain}
local_alias "target" => kpair_interpretation_l N₁ Z'.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l Z')))
local_alias "edge" => image_entry_iff_l e inj full (KP.exists_pair kp) Z'.1
open RandomInput
variable {A' T' t' W' b' C' V' J' H' X' Y' : N₁.Domain}
    (oc : Cond_order_d M C S C) (names : FactorNames_d M C S A T t)
    (step : Two_step_d M C S C b A T W X V) (big : Cond_order_d M X V X)
    (small : Cond_order_d N₁ P' S' P') (next : FactorNames_d N₁ P' S' A' T' t')
    (pool : Name_pool_d N₁ P' A' t' W') (step' : Two_step_d N₁ P' S' P' b' A' T' W' X' V')
    (high : ∀ x, N₁.mem x P' → Entry_d N₁ x b' S')
    (view : PoolView Z Z' e C S W P' S' H')
    {Ξ : N₁.Domain → Prop} (gg : Generic_d N₁ P' S' P' Ξ)
local_alias "zf₁" => ZFC.models_zf_l Z'
local_alias "orig" => fun p => Ξ (e p)
local_alias "oldU" => extension_l M zf C S C orig
local_alias "newU" => extension_l N₁ zf₁ P' S' P' Ξ
local_alias "oldV" => Qval_d M C S C orig
local_alias "newV" => Qval_d N₁ P' S' P' Ξ
variable (gc : Generic_d M C S C orig)
    (m : (oldU).Domain → (newU).Domain)
    (rel : ∀ x y, (oldU).mem x y ↔ (newU).mem (m x) (m y))
    (mi : Function.Injective m) (mo : Function.Surjective m)
variable (fj : N₁.IsSetFunctionFromTo target J' (e W) W')
    (rep : ∀ s r, Entry_d N₁ s r J' → PoolRow_d N₁ r s H' A' P' S')
variable (enum : Nat → N₁.Domain) (onto : Function.Surjective enum)
    {s' u' p' q' : N₁.Domain}
local_alias "nen" => Entry_d N₁
local_alias "pmem" => Mem_force_d M C S C
variable (src : ∀ x, N₁.mem x P' → ∃ p, M.mem p C ∧ e p = x)
    (op : ∀ p q, N₁.mem (e p) P' → N₁.mem (e q) P' → (nen (e p) (e q) S' ↔ ent p q S))
    (dst : ∀ x, N₁.mem x Q' ↔ ∃ y p s,
      M.mem y X ∧ KPair_d M y p s ∧ N₁.mem (e p) P' ∧ e y = x)
    (oq : ∀ x y, N₁.mem (e x) Q' → N₁.mem (e y) Q' → (nen (e x) (e y) R' ↔ ent x y V))
variable {I' L' f' : N₁.Domain}
    (fi : N₁.IsSetFunctionFromTo target I' Q' X') (law : StepImage M N₁ e X P' J' I')
    (old : Section_d pairs X V C S f L)
    (co : ∀ x p, ent x p f ↔ M.mem x X ∧ ∃ s, KPair_d M x p s)
    (new : Section_d target X' V' P' S' f' L')
    (cn : ∀ x p, nen x p f' ↔ N₁.mem x X' ∧ ∃ s, KPair_d N₁ x p s)
    (oq' : Cond_order_d N₁ Q' R' Q') (large : Cond_order_d N₁ X' V' X')
    (dm : Dmap_d Q' R' Q' X' V' X' I')

theoremₛ dense_column (ord : Cond_order_d M X V X) (big : Cond_order_d M C S C)
    (map : Dmap_d X V X C S C F) (ax : ent a x F)
    (le : ∀ b y, ent b y F → (ent y q S ↔ ent b a V))
    (pr : Rpr_d C S C q H) : Rpr_d C S C x H := by
  obtain ⟨ha,hx⟩ := map.domain _ _ ax
  have hq := pr.1.1 _ pr.2.1
  have xq := (le _ _ ax).mpr (ord.refl _ ha.1)
  refine ⟨pr.1,pr.1.2.1 _ _ hq.1 ⟨hx.1,hx.2,xq⟩ pr.2.1,?_⟩
  intro Y oy xy
  apply pr.2.2 _ oy
  apply oy.2.2 _ hq.1 hq.2
  intro r rq
  obtain_dep ⟨b,y,by',yr⟩ := map.dense _ rq.1 rq.2.1
  have hy := (map.domain _ _ by').2
  have ba := (le _ _ by').mp (big.trans _ _ _ hy.1 rq.1 hq.1 yr rq.2.2)
  exact ⟨y,⟨hy.1,hy.2,yr⟩,oy.2.1 _ _ hx.1 ⟨hy.1,hy.2,map.mono _ _ _ _ by' ax ba⟩ xy⟩

include op oq fi law old co new cn oq' large dm in
theoremₛ step_columns {x' a' Y' : N₁.Domain}
    (hp : N₁.mem (e p) P') (px : ent p x L) (pa : nen (e p) a' L')
    (pr : Rpr_d X' V' X' a' Y') (xx : nen (e x) x' I') :
    Rpr_d X' V' X' x' Y' := by
  refine dense_column oq' large dm xx ?_ pr
  intro b y by'
  obtain_dep ⟨u,i,s,t,hu,us,hi,_,yt,rfl⟩ := (law _ _).mp by'
  have ui := (co _ _).mpr ⟨hu,s,us⟩
  have yi := (cn _ _).mpr ⟨fi.output_mem_of_pairMember by',t,yt⟩
  exact ((new.2.2 _ _ _ _ yi pa).trans (op _ _ hi hp)).trans
    ((old.2.2 _ _ _ _ ui px).symm.trans
      (oq _ _ (fi.input_mem_of_pairMember by') (fi.input_mem_of_pairMember xx)).symm)


variable {Φ' h' D' : N₁.Domain}
    (ff : N₁.IsSetFunctionFromTo target Φ' P' D')
    (read : ∀ i x a, nen i x L' → nen i a Φ' → Rpr_d X' V' X' x a)
    (points : ∀ x y i, nen x y I' → (nen x i h' ↔ Rpr_d X' V' X' y i))

include inj full src op dst oq fi law old co new cn oq' large dm ff read points in
theoremₛ pool_columns :
    ∀ v, N₁.mem v P' → ∀ x, nen v x (e L) → ∃ y, nen x y h' ∧ nen v y Φ' := by
  intro v hv x vx
  obtain_dep ⟨p,hp,rfl⟩ := src _ hv
  obtain_dep ⟨j,u,ju,jp,rfl⟩ := image_entry_pull_l kp Z'.1 e inj full vx
  have jp' := inj jp
  subst j
  obtain_dep ⟨hu,s,us⟩ := (co _ _).mp (old.2.1 _ _ ju)
  have live := (dst _).mpr ⟨u,p,s,hu,us,hv,rfl⟩
  obtain_dep ⟨y,_,uy⟩ := fi.2.2 _ live
  obtain_dep ⟨a,_,pa⟩ := new.1.2.2 _ hv
  obtain_dep ⟨Y,_,py⟩ := ff.2.2 _ hv
  have pr := step_columns Z Z' e op oq fi law old co new cn oq' large dm hv ju pa
    (read _ _ _ pa py) uy
  exact ⟨Y,(points _ _ _ uy).mpr pr,py⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
