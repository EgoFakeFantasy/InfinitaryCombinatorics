import Formalizations.UniversalNull.ActionHull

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
local_alias "autoD" => Aut_d M A R A

include hw in
theoremₛ countable_neighborhood (small : card S w) (gens : ∀ s, M.mem s S → autoD s)
    (ai : autoD i) : ∃ N, M.mem i N ∧ card N w ∧ (∀ h, M.mem h N → autoD h) ∧
      ∀ h, M.mem h N → ∀ k, autoD k → AdjacentTo_d M S h k → M.mem k N := by
  obtain_dep ⟨X,act⟩ := all_actions Z A R
  obtainₛ Q,pq := ⟪𝒫(X)⟫
  obtainₛ F,ff,read := ⟪h ∈ X ↦ K ∈ Q | ∀ k, k ∈ K ↔ k ∈ X ∧ adjacentTo_sat_l(S,h,k)⟫ using pairs
  case total =>
    intro h _
    obtainₛ K,cut := ⟪k ∈ X | adjacentTo_sat_l(S,h,k)⟫
    exact ⟨K,cut⟩
  case unique => exact fun _ _ U V u v => Z.1.eq_of_same_members _ _ fun x => (u x).trans (v x).symm
  case bound => exact fun _ K _ rule => (pq K).mpr fun x hx => ((rule x).mp hx).1
  have price h K (hK : ent h K F) : card K w := by
    obtain_dep ⟨hX,rule⟩ := (read h K).mp hK
    refine count_neighbors Z hw small gens ((act h).mp hX) ?_
    intro k hk
    obtain_dep ⟨kx,edge⟩ := (rule k).mp hk
    exact ⟨(act k).mp kx,edge⟩
  obtainₛ P,word := ⟪{i,i}⟫
  have sub : M.MemberSubset P X := by
    intro x hx
    rcases (word x).mp hx with rfl | rfl <;> exact (act _).mpr ai
  have sc := ZF.finite_countable_l pairs zf hw (Guardrail.finite_pair Z hw word)
  obtain_dep ⟨N,pn,nx,size,closed⟩ := ZFC.cc_hull_l pairs Z hw pq ff price sub sc
  refine ⟨N,pn i ((word i).mpr (.inl rfl)),size,fun h hn => (act h).mp (nx h hn),?_⟩
  intro h hn k ak adj
  obtain_dep ⟨K,_,hK⟩ := ff.2.2 h (nx h hn)
  exact closed h K hn hK k ((((read h K).mp hK).2 k).mpr ⟨(act k).mpr ak,adj⟩)

variable (M : Structure.{u}) in
set_predicate Stabilizes_d / stabilizes_m (N g) in M :=
  ⟪∀ h ∈ N, (∃ k ∈ N, composite_sat_l(h,g,k)) ∧ ∃ k ∈ N, composite_sat_l(k,g,h)⟫

theorem reverse_stabilizer (acts : ∀ h, M.mem h N → autoD h) (ag : autoD g)
    (inv : ∀ x y, ent x y f ↔ ent y x g) (stab : Stabilizes_d M N g) : Stabilizes_d M N f := by
  intro h hh
  obtain ⟨⟨k,hk,forward⟩,j,hj,back⟩ := stab h hh
  exact ⟨⟨j,hj,reverse_action (acts j hj) ag inv back⟩,k,hk,reverse_action (acts h hh) ag inv forward⟩

theorem compose_stabilizer (a : Stabilizes_d M N f) (b : Stabilizes_d M N g)
    (prod : Composite_d M f g h) : Stabilizes_d M N h := by
  have compose u v t (c : Composite_d M u f v) (d : Composite_d M v g t) : Composite_d M u h t := by
    intro x y
    constructor
    · intro xy
      obtain ⟨z,xz,zy⟩ := (d x y).mp xy
      obtain ⟨s,xs,sz⟩ := (c x z).mp xz
      exact ⟨s,xs,(prod s y).mpr ⟨z,sz,zy⟩⟩
    rintro ⟨s,xs,sy⟩
    obtain ⟨z,sz,zy⟩ := (prod s y).mp sy
    exact (d x y).mpr ⟨z,(c x z).mpr ⟨s,xs,sz⟩,zy⟩
  intro k hk
  obtain ⟨r,hr,kr⟩ := (a k hk).1
  obtain ⟨s,hs,rs⟩ := (b r hr).1
  obtain ⟨x,hx,xk⟩ := (b k hk).2
  obtain ⟨y,hy,yx⟩ := (a x hx).2
  exact ⟨⟨s,hs,compose k r s kr rs⟩,y,hy,compose y x k yx xk⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
