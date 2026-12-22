import Formalizations.UniversalNull.PoolImages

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

include Z Z' inj in
theoremₛ onto_entries (sur : Function.Surjective e) (mem : ∀ a b, M.mem a b ↔ N₁.mem (e a) (e b)) :
    ∀ x y z, ent x y z ↔ nen (e x) (e y) (e z) := by
  have all q v : N₁.mem v (e q) ↔ ∃ x, M.mem x q ∧ e x = v := by
    obtain_dep ⟨u,rfl⟩ := sur v
    exact (mem _ _).symm.trans ⟨fun h => ⟨u,h,rfl⟩,fun ⟨t,ht,eq⟩ => inj eq ▸ ht⟩
  exact image_entry_iff_l e inj all (KP.exists_pair kp) Z'.1

include oc names step small next step' view fj rep enum onto
theoremₛ pool_member (hp : N₁.mem (e p) P') (sw : M.mem s W) (mem : pmem p s A)
    (sr : nen (e s) s' J') :
    Mem_force_d N₁ P' S' P' (e p) s' A' := by
  apply forced_membership Z' enum onto small hp
    (show Name_d N₁ P' s' from ⟨W',fj.output_mem_of_pairMember sr,step'.closed⟩) next.1
  intro Ξ gg gp y B vy vb
  obtain_dep ⟨gc,m,rel,_,_,_,vals⟩ := pool_images Z Z' e oc names small next step' view gg fj rep
  obtain_dep ⟨a,va⟩ := name_value_l (R := S) (z := C) (U := orig) names.1
  obtain_dep ⟨d,vd⟩ := name_value_l (R := S) (z := C) (U := orig) names.2.1
  obtain_dep ⟨x,vx⟩ := name_value_l (R := S) (z := C) (U := orig)
    (show Name_d M C s from ⟨W,sw,step.closed⟩)
  have xa := (qval_mem_forcing_l oc zf gc vx va).mp ⟨p,gp,mem⟩
  obtain ⟨ma,_,sec⟩ := vals _ _ va vd
  rw [qval_unique_l vy (sec _ _ _ vx xa sr),qval_unique_l vb ma]
  exact (rel _ _).mp xa

theoremₛ pool_order (hp : N₁.mem (e p) P') (hq : N₁.mem (e q) P') (pq : nen (e p) (e q) S')
    (sw : M.mem s W) (mem : pmem p s A) (sr : nen (e s) s' J')
    (uw : M.mem u W) (mem' : pmem q u A) (uv : nen (e u) u' J')
    (le : Rel_force_d M C S C T p s u) : Rel_force_d N₁ P' S' P' T' (e p) s' u' := by
  apply forced_relation Z' enum onto small hp next.2.1
    (show Name_d N₁ P' s' from ⟨W',fj.output_mem_of_pairMember sr,step'.closed⟩)
    (show Name_d N₁ P' u' from ⟨W',fj.output_mem_of_pairMember uv,step'.closed⟩)
  intro Ξ gg gp x' y' d' vx' vy' vd'
  obtain_dep ⟨gc,m,rel,mi,mo,_,vals⟩ := pool_images Z Z' e oc names small next step' view gg fj rep
  obtain_dep ⟨a,va⟩ := name_value_l (R := S) (z := C) (U := orig) names.1
  obtain_dep ⟨d,vd⟩ := name_value_l (R := S) (z := C) (U := orig) names.2.1
  obtain_dep ⟨x,vx⟩ := name_value_l (R := S) (z := C) (U := orig)
    (show Name_d M C s from ⟨W,sw,step.closed⟩)
  obtain_dep ⟨y,vy⟩ := name_value_l (R := S) (z := C) (U := orig)
    (show Name_d M C u from ⟨W,uw,step.closed⟩)
  have xa := (qval_mem_forcing_l oc zf gc vx va).mp ⟨p,gp,mem⟩
  have ya := (qval_mem_forcing_l oc zf gc vy va).mp ⟨q,gg.upward _ _ gp hq pq,mem'⟩
  obtain ⟨_,md,sec⟩ := vals _ _ va vd
  rw [qval_unique_l vx' (sec _ _ _ vx xa sr),qval_unique_l vy' (sec _ _ _ vy ya uv),qval_unique_l vd' md]
  exact (onto_entries (preserves_zfc_l oc Z gc) (preserves_zfc_l small Z' gg) m mi mo rel _ _ _).mp
    ((rel_force_truth_l oc zf gc vx vy vd).mp ⟨p,gp,le⟩)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
