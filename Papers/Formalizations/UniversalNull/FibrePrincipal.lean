import Formalizations.UniversalNull.FibreRefine
import Formalizations.UniversalNull.RestrictionMap
import Formalizations.UniversalNull.OccurrenceName
import Formalizations.UniversalNull.FibreLive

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
variable (reg : Regular_d M D V B T z) (alg : BooleanZF.Cba_d pairs B T z)
    (ro : Regular_d M C S A R z) (big : BooleanZF.Cba_d pairs A R z)
    (emb : Embedding_d pairs C f B T z A R L U)
    {N₁ : Structure.{u}} (e : M.Domain → N₁.Domain) (inj : Function.Injective e)
    {Q' : N₁.Domain} (live : Qread_d e Ω B A R z L Q')
variable (Z' : N₁.Models ZFC) (full : ∀ q v, N₁.mem v (e q) ↔ ∃ x, M.mem x q ∧ e x = v)
    {P' S' R' : N₁.Domain} (src : ∀ p, N₁.mem p P' ↔ ∃ x, M.mem x C ∧ Accepted M f Ω x ∧ e x = p)
    (op : ∀ p q, N₁.mem (e p) P' → N₁.mem (e q) P' →
      (Entry_d N₁ (e p) (e q) S' ↔ ent p q S))
    (oq : ∀ X Y, N₁.mem (e X) Q' → N₁.mem (e Y) Q' →
      (Entry_d N₁ (e X) (e Y) R' ↔ ent X Y R))

include oc ro in
theoremₛ principal_table :
    ∃ h, fn h C A ∧ ∀ p X, ent p X h → Rpr_d C S C p X := by
  obtain_dep ⟨h,fh,law⟩ := rpr_graph_l zf oc (full_open Z C S) (K := A) (fun X =>
    (ro.1 _).trans ⟨fun op => ⟨op,fun p hp => (op.1 _ hp).1⟩,And.left⟩)
  exact ⟨h,fh,fun p X px => ((law _ _).mp px).2⟩

include od oc pr gen reg alg ro big emb inj live Z' full src op oq in
theoremₛ fibre_principal (fh : fn h C A) (law : ∀ p X, ent p X h → Rpr_d C S C p X) :
    ∃ g, Dmap_d P' S' P' Q' R' Q' g ∧
      ∀ p X, Entry_d N₁ p X g ↔ N₁.mem p P' ∧ Entry_d N₁ p X (e h) := by
  have read {X} (xa : M.mem X A) := live_open Z od pr gen reg alg ro big emb e inj live xa
  have hx X (hX : N₁.mem (e X) Q') : M.mem X A := by
    obtain_dep ⟨Y,hy,_,eq,_⟩ := (live _).mp hX
    exact inj eq ▸ hy
  refine restriction_map Z Z' e inj full fh ?_ ?_ op oq ?_ ?_ ?_ ?_
  · intro p hp
    obtain_dep ⟨x,hx,_,eq⟩ := (src _).mp hp
    exact ⟨x,hx,eq⟩
  · intro v hv
    obtain_dep ⟨X,hX,_,eq,_⟩ := (live _).mp hv
    exact ⟨X,hX,eq⟩
  · intro p X hp px
    obtain_dep ⟨q,_,aq,eq⟩ := (src _).mp hp
    exact (read (fh.output_mem_of_pairMember px)).mpr ⟨p,(law _ _ px).2.1,inj eq ▸ aq⟩
  · intro p q X Y px qy pq
    have hp := fh.input_mem_of_pairMember px
    exact (ro.2.2 _ _).mpr ⟨fh.output_mem_of_pairMember px,fh.output_mem_of_pairMember qy,
      (law _ _ px).mono_l (law _ _ qy) ⟨hp,proper Z hp,pq⟩⟩
  · intro p q X Y W px qy hw wx wy
    obtain_dep ⟨r,rw,ar⟩ := (read (hx _ hw)).mp hw
    obtain_dep ⟨a,ha,ap,aq,aa⟩ := live_compatible Z oc pr gen (law _ _ px) (law _ _ qy)
      (((ro.2.2 _ _).mp wx).2.2 _ rw) (((ro.2.2 _ _).mp wy).2.2 _ rw) ar
    exact ⟨a,(src _).mpr ⟨a,ha,aa,rfl⟩,ap,aq⟩
  intro X hX
  have opX := (ro.1 X).mp (hx _ hX)
  obtain_dep ⟨p,px,ap⟩ := (read (hx _ hX)).mp hX
  have hp := (opX.1 _ px).1
  obtain_dep ⟨Y,hy,py⟩ := fh.2.2 p hp
  exact ⟨p,Y,(src _).mpr ⟨p,hp,ap,rfl⟩,py,(ro.2.2 _ _).mpr
    ⟨hy,hx _ hX,(law _ _ py).2.2 _ opX px⟩⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
