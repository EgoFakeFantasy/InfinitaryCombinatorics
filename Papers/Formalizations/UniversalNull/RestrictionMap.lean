import Formalizations.UniversalNull.Coordinates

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

include Z' inj full in
theoremₛ restriction_pattern (fe : fn h C A)
    (src : ∀ p, N₁.mem p P' → ∃ x, M.mem x C ∧ e x = p)
    (dst : ∀ a, N₁.mem a Q' → ∃ X, M.mem X A ∧ e X = a)
    (op : ∀ p q, N₁.mem (e p) P' → N₁.mem (e q) P' →
      (Entry_d N₁ (e p) (e q) S' ↔ ent p q S))
    (oq : ∀ X Y, N₁.mem (e X) Q' → N₁.mem (e Y) Q' →
      (Entry_d N₁ (e X) (e Y) R' ↔ ent X Y R))
    (stay : ∀ p X, N₁.mem (e p) P' → ent p X h → N₁.mem (e X) Q')
    (mono : ∀ p q X Y, ent p X h → ent q Y h → ent p q S → ent X Y R)
    (meet : ∀ p q X Y W, ent p X h → ent q Y h → N₁.mem (e W) Q' →
      ent W X R → ent W Y R → ∃ r, N₁.mem (e r) P' ∧ ent r p S ∧ ent r q S) :
    ∃ g, N₁.IsSetFunctionFromTo target g P' Q' ∧
      (∀ p q X Y, Entry_d N₁ p X g → Entry_d N₁ q Y g → Entry_d N₁ p q S' → Entry_d N₁ X Y R') ∧
      (∀ p q X Y, Entry_d N₁ p X g → Entry_d N₁ q Y g →
        Cmp_d N₁ Q' R' Q' X Y → Cmp_d N₁ P' S' P' p q) ∧
      ∀ p X, Entry_d N₁ p X g ↔ N₁.mem p P' ∧ Entry_d N₁ p X (e h) := by
  let h' := e h
  have eh : N₁.IsSetFunctionFromTo target (e h) (e C) (e A) := image_function_l e inj full fe
  obtainₛ g,fg,law := ⟪p ∈ P' ↦ X ∈ Q' | entry_sat_l(p,X,h')⟫ using target
  case total =>
    intro p hp
    obtain_dep ⟨x,hx,rfl⟩ := src p hp
    obtain_dep ⟨X,_,xX⟩ := fe.2.2 _ hx
    exact ⟨e X,(edge _ _ _).mp xX⟩
  case unique => exact fun _ _ _ _ => eh.1.2 _ _ _
  case bound =>
    intro p X hp px
    obtain_dep ⟨r,U,ru,rfl,rfl⟩ := image_entry_pull_l kp Z'.1 e inj full px
    exact stay _ _ hp ru
  refine ⟨g,fg,?_,?_,law⟩
  · intro p q X Y px qy pq
    obtain_dep ⟨a,U,au,rfl,rfl⟩ := image_entry_pull_l kp Z'.1 e inj full ((law _ _).mp px).2
    obtain_dep ⟨b,W,bw,rfl,rfl⟩ := image_entry_pull_l kp Z'.1 e inj full ((law _ _).mp qy).2
    exact (oq _ _ (fg.output_mem_of_pairMember px) (fg.output_mem_of_pairMember qy)).mpr
      (mono _ _ _ _ au bw ((op _ _ ((law _ _).mp px).1 ((law _ _).mp qy).1).mp pq))
  · rintro p q X Y px qy ⟨s,sx,sy⟩
    obtain_dep ⟨a,U,au,rfl,rfl⟩ := image_entry_pull_l kp Z'.1 e inj full ((law _ _).mp px).2
    obtain_dep ⟨b,W,bw,rfl,rfl⟩ := image_entry_pull_l kp Z'.1 e inj full ((law _ _).mp qy).2
    obtain_dep ⟨K,_,rfl⟩ := dst _ sx.1
    obtain_dep ⟨r,hr,ra,rb⟩ := meet _ _ _ _ _ au bw sx.1
      ((oq _ _ sx.1 (fg.output_mem_of_pairMember px)).mp sx.2.2)
      ((oq _ _ sx.1 (fg.output_mem_of_pairMember qy)).mp sy)
    exact ⟨e r,⟨hr,proper Z' hr,(op _ _ hr ((law _ _).mp px).1).mpr ra⟩,
      (op _ _ hr ((law _ _).mp qy).1).mpr rb⟩

include Z' inj full in
theoremₛ restriction_map (fe : fn h C A)
    (src : ∀ p, N₁.mem p P' → ∃ x, M.mem x C ∧ e x = p)
    (dst : ∀ a, N₁.mem a Q' → ∃ X, M.mem X A ∧ e X = a)
    (op : ∀ p q, N₁.mem (e p) P' → N₁.mem (e q) P' →
      (Entry_d N₁ (e p) (e q) S' ↔ ent p q S))
    (oq : ∀ X Y, N₁.mem (e X) Q' → N₁.mem (e Y) Q' →
      (Entry_d N₁ (e X) (e Y) R' ↔ ent X Y R))
    (stay : ∀ p X, N₁.mem (e p) P' → ent p X h → N₁.mem (e X) Q')
    (mono : ∀ p q X Y, ent p X h → ent q Y h → ent p q S → ent X Y R)
    (meet : ∀ p q X Y W, ent p X h → ent q Y h → N₁.mem (e W) Q' →
      ent W X R → ent W Y R → ∃ r, N₁.mem (e r) P' ∧ ent r p S ∧ ent r q S)
    (dense : ∀ X, N₁.mem (e X) Q' → ∃ p Y, N₁.mem (e p) P' ∧ ent p Y h ∧ ent Y X R) :
    ∃ g, Dmap_d P' S' P' Q' R' Q' g ∧
      ∀ p X, Entry_d N₁ p X g ↔ N₁.mem p P' ∧ Entry_d N₁ p X (e h) := by
  obtain_dep ⟨g,fg,mon,cmp,law⟩ := restriction_pattern Z Z' e inj full fe src dst op oq stay mono meet
  refine ⟨g,⟨?_,?_,fg.1.2,mon,cmp,?_⟩,law⟩
  · intro p hp _
    obtain_dep ⟨X,_,px⟩ := fg.2.2 _ hp
    exact ⟨X,px⟩
  · intro p X px
    have hp := fg.input_mem_of_pairMember px
    have hx := fg.output_mem_of_pairMember px
    exact ⟨⟨hp,proper Z' hp⟩,hx,proper Z' hx⟩
  intro X hx _
  obtain_dep ⟨Y,_,rfl⟩ := dst _ hx
  obtain_dep ⟨p,U,hp,pu,uy⟩ := dense _ hx
  exact ⟨e p,e U,(law _ _).mpr ⟨hp,(edge _ _ _).mp pu⟩,(oq _ _ (stay _ _ hp pu) hx).mpr uy⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
