import Formalizations.UniversalNull.AppendCone
import Formalizations.UniversalNull.ConeTables
import Formalizations.UniversalNull.RunTowers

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
open YesMetaZFC.SetTheory.Combinatorics
variable {θ θ₀ θ₁ Δ : M.Domain}
variable (reg : M.IsRegularCardinal pairs k) (ak : M.mem a k)
open Insertion
variable {i₀ i₁ i₂ Γ Θ Φ Ψ Ω Λ : M.Domain}

variable (graph : ∀ f, M.mem f D → M.IsSetRelation pairs f)
    (edge : ∀ i j f, DiagramMap_d M E i j f → M.mem f D ∧ ent j i Δ)
    (comp : ∀ i j l f g, DiagramMap_d M E i j f → DiagramMap_d M E j l g →
      ∃ h, DiagramMap_d M E i l h ∧ Composite_d M f g h)
variable (self : ∀ e, M.mem e I → ent e e Δ)
    (lift : ∀ e g, M.mem e I → M.mem g I → ent g e Δ → ∃ f, DiagramMap_d M E e g f)
    (limits : ∀ θ s, M.mem θ k → M.IsLimitOrdinal θ → DiagramRun_d pairs I D E C θ s →
      ∃ x, DiagramCone_d pairs I D E C θ s x)

include graph edge comp self lift limits reg ak in
theoremₛ diagram_towers : TowersOn_d pairs a I Δ := by
  obtain_dep ⟨X,R,L,pr,space,read,moves⟩ := cone_tables Z reg I D E C
  refine towers_of_runs (L := L) Z reg ak pr self ?_ ?_ ?_ ?_
  · intro s x e r sx xe j y g jy yg
    obtain_dep ⟨θ,hθ,fs⟩ := r.1
    obtain_dep ⟨G,xg⟩ := ((read _ _).mp xe).2
    obtain_dep ⟨F,yf⟩ := ((read _ _).mp yg).2
    obtain_dep ⟨i,_,H,xh,_,faces⟩ := ((moves _ _ hθ fs x).mp sx).1
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M xg xh
    have seq : M.IsSequenceOfLength pairs s θ := ⟨reg.1.1.mem hθ,fs.1,fs.2.1⟩
    obtain_dep ⟨f,_,map,_⟩ := faces_read Z seq faces (fs.input_mem_of_pairMember jy)
      (show RunAt_d M s j g F from ⟨y,jy,yf⟩)
    exact (edge _ _ _ map).2
  · intro s empty e he
    have none i y (iy : ent i y s) : False := by
      obtain_dep ⟨p,_,hp⟩ := iy
      exact empty p hp
    have ff A : fn s s A := by
      refine ⟨⟨fun _ h => (empty _ h).elim,fun _ _ _ ix _ => (none _ _ ix).elim⟩,
        fun _ => ⟨fun h => (empty _ h).elim,?_⟩,fun _ h => (empty _ h).elim⟩
      rintro ⟨y,iy⟩
      exact (none _ _ iy).elim
    have sk := reg.1.1.empty_mem_of_nonempty kp reg.isLimitOrdinal.2.1 empty
    obtain_dep ⟨x,xe⟩ := (pairs).total e s
    refine ⟨x,(moves _ _ sk (ff X) x).mpr ⟨⟨e,he,s,xe,ff D,fun i hi => (empty _ hi).elim⟩,?_⟩,
      (read _ _).mpr ⟨(space _).mpr ⟨e,he,s,⟨s,sk,ff D⟩,xe⟩,s,xe⟩⟩
    intro lim
    obtain_dep ⟨j,hj⟩ := lim.2.1
    exact (empty j hj).elim
  · intro s x e g r last xe hg ge
    obtain_dep ⟨θ,hθ,fs⟩ := r.1
    have line := run_diagram Z reg moves r fs
    obtain_dep ⟨j,jx,max⟩ := last
    have hj := fs.input_mem_of_pairMember jx
    have stop l (hl : M.mem l θ) (jl : M.mem j l) : False := by
      obtain_dep ⟨y,_,ly⟩ := fs.2.2 l hl
      exact max _ _ ly jl
    have endAt l (hl : M.mem l θ) : l = j ∨ M.mem l j := by
      rcases line.1.1.compare_eq_l Z.1 hl hj with rfl | lj | jl
      · exact .inl rfl
      · exact .inr lj
      exact (stop _ hl jl).elim
    obtain_dep ⟨f,a⟩ := lift _ _ (pr.output_mem_of_pairMember xe) hg ge
    obtain_dep ⟨G,xg⟩ := ((read _ _).mp xe).2
    obtain_dep ⟨F,ff,faces,_⟩ := append_cone Z graph edge comp line hj endAt ⟨x,jx,xg⟩ a
    obtain_dep ⟨y,yg⟩ := (pairs).total g F
    refine ⟨y,(moves _ _ hθ fs y).mpr ⟨⟨g,hg,F,yg,ff,faces⟩,?_⟩,
      (read _ _).mpr ⟨(space _).mpr ⟨g,hg,F,⟨θ,hθ,ff⟩,yg⟩,F,yg⟩⟩
    intro lim
    obtain_dep ⟨l,hl,jl⟩ := lim.2.2 _ hj
    exact (stop l hl jl).elim
  intro θ s hθ lim fs r
  obtain_dep ⟨x,c⟩ := limits θ s hθ lim (run_diagram Z reg moves r fs)
  obtain_dep ⟨e,he,F,xe,ff,_⟩ := c.1
  exact ⟨x,(space _).mpr ⟨e,he,F,⟨θ,hθ,ff⟩,xe⟩,(moves _ _ hθ fs x).mpr c⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
