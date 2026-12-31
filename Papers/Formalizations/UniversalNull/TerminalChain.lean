import Formalizations.UniversalNull.StackFaces
import Formalizations.UniversalNull.StateContinuity

/-! A common endpoint can be the dense direct limit or a completion of it. The final index has no predecessor, so it carries no new successor-square hypothesis. -/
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
variable (baseLine : OrderChain_d pairs θ B G)
    (threads : ThreadUnion_d pairs θ E A X) (baseSet : ThreadUnion_d pairs θ B G Y)
    (ord : ThreadOrder_d M θ E X R) (lowOrd : ThreadOrder_d M θ B Y S)
local_alias "lowEnds" => baseLine.2.2.2.1
local_alias "lowBond" => baseLine.2.2.2.2.1
variable (maps : ChainMaps_d pairs θ E A B G F)
variable {Δ Γ Λ Φ Ψ Ξ Θ : M.Domain}
variable (tops : SingleRow_d M H)
    (issued : ∀ i, M.mem i θ → ∃ b, ent i b H)
variable (legs : SingleRow_d M J)
    (foot : ∀ i, M.mem i θ → ∃ L I, PriceLeg_d M J i L I)
variable (crown : ∀ i, M.mem i θ → ∀ D V b, OrderAt_d M B i D V → ent i b H →
    M.mem b D ∧ ∀ p, M.mem p D → ent p b V)
    (proj : ∀ i, M.mem i θ → ∀ D V U T f, OrderAt_d M E i D V → OrderAt_d M B i U T →
      ent i f F → Projection_d pairs D V U T f)
    (steps : ∀ j, M.mem j θ → ∀ i, M.mem i j → M.SuccessorOf j i →
      ∀ D V b C S f U T c X R h L I, StackEntry_d M E B F H i D V b C S f →
      StackEntry_d M E B F H j U T c X R h → StackLink_d M A G i j L I →
      StateSquare_d M w D V b C S f U T c X R h L I)
    (cont : ∀ k, M.mem k θ → (∃ i, M.mem i k) → (∀ j, M.mem j k → ∃ i, M.mem i k ∧ M.mem j i) →
      ∀ X R, OrderAt_d M E k X R → ∀ y, M.mem y X → ∃ x, M.mem x X ∧
      ∃ i, M.mem i k ∧ ∃ g I p, PriceLink_d M A i k g I ∧ ent p x I ∧ ent x y R)
variable (lim : ∀ j, M.mem j θ → ∃ i, M.mem i θ ∧ M.mem j i)
    (apex : PricedVertex_d pairs Y T c X R h)
    (faces : ∀ i, M.mem i θ → ∀ D V b C S f L I, StackEntry_d M E B F H i D V b C S f →
      PriceLeg_d M J i L I → LimitFace_d pairs D V b C S f Y T X R h L I)
    (paths : ∀ j, M.mem j θ → ∀ i, M.mem i j → ∀ L I O N W K, StackLink_d M A G i j L I →
      PriceLeg_d M J j O N → PriceLeg_d M J i W K → Composite_d M L O W ∧ Composite_d M I N K)
    (cover : ∀ y, M.mem y X → ∃ x, M.mem x X ∧ ∃ i, M.mem i θ ∧
      ∃ L I p, PriceLeg_d M J i L I ∧ ent p x I ∧ ent x y R)

include line baseLine maps tops issued legs foot crown proj steps cont lim apex faces paths cover

theoremₛ terminal_chain (suc : M.SuccessorOf η θ) :
    ∃ Δ Γ, StateChain_d pairs w η Δ Γ ∧ PriceLevel_d M Δ θ Y T c X R h ∧
      (∀ i, M.mem i θ → ∀ D V b C S f, StackEntry_d M E B F H i D V b C S f →
        PriceLevel_d M Δ i D V b C S f) ∧
      ∀ i, M.mem i θ → ∀ L I, PriceLeg_d M J i L I → PriceLink_d M Γ i θ L I := by
  obtain_dep ⟨Δ,uv,last,old⟩ := terminal_levels Z line baseLine maps tops issued suc Y T c X R h
  obtain_dep ⟨Γ,ua,endMap,links⟩ := terminal_links Z line baseLine legs foot suc
  have row {i D V b C S f} (hi : M.mem i θ) (p : PriceLevel_d M Δ i D V b C S f) :=
    stack_read Z line baseLine maps issued uv old hi p
  have edge {j i L I} (hj : M.mem j θ) (ij : M.mem i j) (p : PriceLink_d M Γ i j L I) :=
    stack_link_read Z line baseLine ua links hj ij p
  have leg {i L I} (hi : M.mem i θ) (p : PriceLink_d M Γ i θ L I) : PriceLeg_d M J i L I := by
    obtain_dep ⟨_,_,v⟩ := foot _ hi
    obtain ⟨rfl,rfl⟩ := same_link Z ua p (endMap _ hi _ _ v)
    exact v
  refine ⟨Δ,Γ,⟨KP.successor_isOrdinal kp line.1 suc,uv,ua,?_,?_,?_,?_,?_⟩,last,old,endMap⟩
  · intro i hi
    rcases succ_cases Z suc hi with lt | rfl
    · obtain_dep ⟨D,V,b,C,S,f,a⟩ := choose_stack Z line baseLine maps issued lt
      exact ⟨D,V,b,C,S,f,old _ lt _ _ _ _ _ _ a,stack_vertex Z line baseLine crown proj lt a⟩
    exact ⟨Y,T,c,X,R,h,last,apex⟩
  · intro j hj i ij
    rcases succ_cases Z suc hj with lt | rfl
    · obtain_dep ⟨L,I,a⟩ := choose_link Z line baseLine lt ij
      exact ⟨L,I,links _ lt _ ij _ _ a⟩
    obtain_dep ⟨L,I,a⟩ := foot _ ij
    exact ⟨L,I,endMap _ ij _ _ a⟩

  · intro j hj i ij D V b C S f U T' c' X' R' h' L I v a li
    rcases succ_cases Z suc hj with lt | rfl
    · have hi := line.1.transitive _ lt _ ij
      exact ⟨stack_face Z line baseLine maps crown proj lt ij (row hi v) (row lt a) (edge lt ij li),
        fun next => steps _ lt _ ij next _ _ _ _ _ _ _ _ _ _ _ _ _ _ (row hi v) (row lt a) (edge lt ij li)⟩
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := same_level uv last a
    refine ⟨faces _ ij _ _ _ _ _ _ _ _ (row ij v) (leg ij li),?_⟩
    intro next
    obtain_dep ⟨k,hk,ik⟩ := lim _ ij
    rcases (next _).mp hk with ki | eq
    · exact (proper Z ((line.1.mem hk).transitive _ ik _ ki) rfl).elim
    exact (proper Z ik (Z.1.eq_of_same_members _ _ eq).symm).elim
  · intro k hk j jk i ij L I O N W K a d v
    rcases succ_cases Z suc hk with lt | rfl
    · have hj := line.1.transitive _ lt _ jk
      have ik := (line.1.mem lt).transitive _ jk _ ij
      exact stack_composite Z line baseLine lt jk ij (edge hj ij a) (edge lt jk d) (edge lt ik v)
    exact paths _ jk _ ij _ _ _ _ _ _ (edge jk ij a) (leg jk d) (leg (line.1.transitive _ jk _ ij) v)
  intro k hk ne lk U T' c' X' R' h' a y hy
  rcases succ_cases Z suc hk with lt | rfl
  · obtain_dep ⟨x,hx,i,ik,L,I,p,u,px,xy⟩ := stack_dense Z baseLine cont lt ne lk (row lt a).2.2.1 hy
    exact ⟨x,hx,i,ik,L,I,p,links _ lt _ ik _ _ u,px,xy⟩
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := same_level uv last a
  obtain_dep ⟨x,hx,i,hi,L,I,p,u,px,xy⟩ := cover _ hy
  exact ⟨x,hx,i,hi,L,I,p,endMap _ hi _ _ u,px,xy⟩

include hw in
theoremₛ terminal_squares (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hi : M.mem i θ) (a : StackEntry_d M E B F H i D V b C S f) (li : PriceLeg_d M J i L I) :
    StateSquare_d M w D V b C S f Y T c X R h L I ∧ (Fa_d pairs w D V b C S f → Fa_d pairs w Y T c X R h) := by
  obtain_dep ⟨η,suc⟩ := KP.exists_successor kp θ
  obtain_dep ⟨Δ,Γ,chain,last,old,links⟩ :=
    terminal_chain Z line baseLine maps tops issued legs foot crown proj steps cont lim apex faces paths cover suc
  exact state_continuity Z enum onto _ _ _ _ hw chain _ suc.predecessor_mem _ hi
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ (old _ hi _ _ _ _ _ _ a) last (links _ hi _ _ li)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
