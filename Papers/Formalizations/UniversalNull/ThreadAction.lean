import Formalizations.UniversalNull.CompletedLeg
import Formalizations.UniversalNull.GroupImage
import Formalizations.UniversalNull.RightAction
import Formalizations.UniversalNull.ChainMaps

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
open Forest Insertion Samples
variable {θ θ₀ θ₁ u₂ v₀ v₁ v₂ f₀ f₁ F₀ F₁ D₀ D₁ O₀ O₁ R₀ R₁ S₀ S₁ : M.Domain}
variable (line : OrderChain_d pairs θ E A)
local_alias "endpoints" => line.2.2.2.1
local_alias "bond" => line.2.2.2.2.1
local_alias "joins" => line.2.2.2.2.2.1
local_alias "triples" => line.2.2.2.2.2.2
variable {Δ Γ Λ Φ Ψ Ξ Θ z₀ z₁ : M.Domain}
variable (high : ThreadLimit_d pairs θ E A X R)
    (up : OpenPart_d pairs X R K₀ V₀ z₀ X₀ R₀ Φ)
    (upper : ∀ i, M.mem i θ → ∀ D V, OrderAt_d M E i D V → BooleanStage_d pairs D V)
open Support
variable {g₀ g₁ g₂ g₃ h₀ h₁ h₂ h₃ : M.Domain}

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate ChainAut_d / chainAut_m (θ E A F) in M using I₀ :=
  ⟪chainMaps_sat_l(θ,E,A,E,A,F) ∧
    ∀ i ∈ θ, ∀ D V f, orderAt_sat_l(E,i,D,V) → entry_sat_l(i,f,F) → aut_sat_l(D,V,D,f)⟫

variable (moves : ChainAut_d pairs θ E A F) (onX : ThreadMap_d pairs θ A A F X X h)

theoremₛ thread_map_unique (hx : ThreadUnion_d pairs θ E A X) (l : ChainMaps_d pairs θ E A E A F)
    (first : ThreadMap_d pairs θ A A F X X h) (next : ThreadMap_d pairs θ A A F X X g) : h = g := by
  apply first.1.1.1.eq_of_pairMember_iff Z.1 next.1.1.1
  intro x y
  have same u v (xu : ent x u h) (xv : ent x v g) : u = v := by
    obtain_dep ⟨i,hi,p,⟨D,V,e,hp⟩,tx⟩ := (hx _).mp (first.1.input_mem_of_pairMember xu)
    obtain_dep ⟨f,fi⟩ := l.2.1 _ hi
    obtain_dep ⟨q,_,pq⟩ := (l.2.2.1 _ hi _ _ _ _ _ e e fi).2.2 _ hp
    exact thread_unique Z (first.2 _ hi _ _ _ _ _ fi pq xu tx) (next.2 _ hi _ _ _ _ _ fi pq xv tx)
  constructor
  · intro xy
    obtain_dep ⟨v,_,xv⟩ := next.1.2.2 _ (first.1.input_mem_of_pairMember xy)
    exact (same _ _ xy xv).symm ▸ xv
  intro xy
  obtain_dep ⟨u,_,xu⟩ := first.1.2.2 _ (next.1.input_mem_of_pairMember xy)
  exact same _ _ xu xy ▸ xu

include line high moves onX in
theoremₛ thread_automorphism : Aut_d M X R X h := by
  have order x y u v (xu : ent x u h) (yv : ent y v h) : ent x y R ↔ ent u v R := by
    have hx := onX.1.input_mem_of_pairMember xu
    have hy := onX.1.input_mem_of_pairMember yv
    obtain_dep ⟨i,hi,p,q,⟨D,V,e,hp⟩,⟨_,_,d,hq⟩,tx,ty⟩ := align_threads Z line line high.1 high.1 hx hy
    obtain ⟨rfl,rfl⟩ := same_order_at Z line e d
    obtain_dep ⟨f,fi⟩ := moves.1.2.1 _ hi
    have a := moves.2 _ hi _ _ _ e fi
    obtain_dep ⟨r,pr⟩ := a.total _ hp
    obtain_dep ⟨s,qs⟩ := a.total _ hq
    have tu := onX.2 _ hi _ _ _ _ _ fi pr xu tx
    have tv := onX.2 _ hi _ _ _ _ _ fi qs yv ty
    exact (thread_below Z line high.1 high.2.1 hi e hx (thread_base Z hi tx) hq ty).trans
      ((a.order _ _ _ _ pr qs).trans
        (thread_below Z line high.1 high.2.1 hi e (onX.1.output_mem_of_pairMember xu)
          (thread_base Z hi tu) (a.domain _ _ qs).2 tv).symm)
  refine aut_of_bij_l Z.1 (KP.exists_pair kp) ⟨⟨onX.1,?_⟩,?_⟩ order ?_
  · intro x y u xu yu
    have hx := onX.1.input_mem_of_pairMember xu
    have hy := onX.1.input_mem_of_pairMember yu
    obtain_dep ⟨i,hi,p,q,⟨D,V,e,hp⟩,⟨_,_,d,hq⟩,tx,ty⟩ := align_threads Z line line high.1 high.1 hx hy
    obtain ⟨rfl,rfl⟩ := same_order_at Z line e d
    obtain_dep ⟨f,fi⟩ := moves.1.2.1 _ hi
    have a := moves.2 _ hi _ _ _ e fi
    obtain_dep ⟨r,pr⟩ := a.total _ hp
    obtain_dep ⟨s,qs⟩ := a.total _ hq
    have tu := onX.2 _ hi _ _ _ _ _ fi pr xu tx
    have tv := onX.2 _ hi _ _ _ _ _ fi qs yu ty
    obtain rfl := coordinate_unique Z high.1 (onX.1.output_mem_of_pairMember xu)
      (thread_base Z hi tu) (thread_base Z hi tv)
    obtain rfl := a.injective _ _ _ pr qs
    exact thread_unique Z tx ty
  · intro y hy
    obtain_dep ⟨i,hi,q,⟨D,V,e,hq⟩,ty⟩ := (high.1 _).mp hy
    obtain_dep ⟨f,fi⟩ := moves.1.2.1 _ hi
    have a := moves.2 _ hi _ _ _ e fi
    obtain_dep ⟨p,pq⟩ := a.onto _ hq
    have hp : PointAt_d M E i p := ⟨D,V,e,(a.domain _ _ pq).1⟩
    obtain_dep ⟨x,tx⟩ := make_thread Z line hi hp
    have hx := (high.1 _).mpr ⟨i,hi,p,hp,tx⟩
    obtain_dep ⟨z,_,xz⟩ := onX.1.2.2 _ hx
    obtain rfl := thread_unique Z ty (onX.2 _ hi _ _ _ _ _ fi pq xz tx)
    exact ⟨x,hx,xz⟩
  intro x y xy
  exact ⟨fun e => (proper Z (onX.1.input_mem_of_pairMember xy) e).elim,
    fun e => (proper Z (onX.1.output_mem_of_pairMember xy) e).elim⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
