import Formalizations.UniversalNull.PositiveCarrier
import Formalizations.UniversalNull.Evaluation

/-! Rules for an embedded column. Lower bounds on a column and its complements force exact agreement even for an incomplete evaluation. -/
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
open Forest Insertion Samples Samples.Pricing Samples.Disintegration Birth BooleanZF
variable {Γ Ψ Φ : M.Domain}
variable (alg : Cba_d pairs A R z) (big : Cba_d pairs B S z)
    (pos : PositiveCarrier_d pairs B S z D V b)
    (base : Cba_d pairs K L o) (src : Bh_d pairs K L o A R z f)
    (dst : Bh_d pairs K L o B S z g)
    (inj : ∀ i j x, ent i x f → ent j x f → i = j)

variable (M : Structure.{u}) in
set_predicate ColumnRules_d / columnRules_m (D f g F) in M :=
  ⟪∀ x p, entry_sat_l(x,p,F) ↔ p ∈ D ∧ ∃ i, entry_sat_l(i,x,f) ∧ entry_sat_l(i,p,g)⟫

include big pos in
theoremₛ carrier_greatest : ∀ x, M.mem x B → ent x b S := by
  intro x hx
  by_cases eq : x = z
  · exact eq.symm ▸ big.bot_le b ((pos.1.1 _).mp pos.2.2.1).1
  exact ((pos.1.2 _ _).mp (pos.2.2.2 _ ((pos.1.1 _).mpr ⟨hx,eq⟩))).2.2

include alg big pos base src dst inj in
theoremₛ column_rules :
    ∃ F, ColumnRules_d M D f g F ∧ Rules_d M A R z D V b F := by
  obtainₛ U,un := ⟪A ∪ D⟫
  obtainₛ F,gr,read := ⟪x,p ∈ U | p ∈ D ∧ ∃ i, entry_sat_l(i,x,f) ∧ entry_sat_l(i,p,g)⟫ using pairs
  have col : ColumnRules_d M D f g F := by
    intro x p
    apply (read x p).trans
    refine ⟨fun u => u.2.2,?_⟩
    rintro ⟨hp,i,ix,ip⟩
    exact ⟨(un _).mpr (.inl (src.function.output_mem_of_pairMember ix)),
      (un _).mpr (.inr hp),hp,i,ix,ip⟩
  refine ⟨F,col,?_,?_,?_⟩
  · intro x p xp
    obtain_dep ⟨hp,i,ix,ip⟩ := (col _ _).mp xp
    refine ⟨src.function.output_mem_of_pairMember ix,?_,hp⟩
    intro eq
    subst x
    have io := inj i o z ix src.zero
    subst i
    exact ((pos.1.1 _).mp hp).2 (dst.function.1.2 _ _ _ ip dst.zero)
  · obtain_dep ⟨n,neg⟩ := base.imp o o base.bot_mem base.bot_mem
    obtain_dep ⟨x,_,nx⟩ := src.function.2.2 _ neg.1
    obtain_dep ⟨y,hy,ny⟩ := dst.function.2.2 _ neg.1
    have top := dst.neg _ _ _ _ dst.zero ny neg
    have hb := ((pos.1.1 _).mp pos.2.2.1).1
    have by' := (top.2 b hb).mpr (fun _ m => (meet_bounds_d pairs big.order m).2)
    have eq := big.order.antisymm y b hy hb (carrier_greatest Z big pos y hy) by'
    exact ⟨x,(col _ _).mpr ⟨pos.2.2.1,n,nx,eq ▸ ny⟩⟩
  intro x p y q xp yq r hr rp rq
  obtain_dep ⟨_,i,ix,ip⟩ := (col _ _).mp xp
  obtain_dep ⟨_,j,jy,jq⟩ := (col _ _).mp yq
  obtain_dep ⟨m,meet⟩ := base.meet i j (src.function.input_mem_of_pairMember ix)
    (src.function.input_mem_of_pairMember jy)
  obtain_dep ⟨a,_,ma⟩ := src.function.2.2 _ meet.1
  obtain_dep ⟨s,hs,ms⟩ := dst.function.2.2 _ meet.1
  obtain ⟨rb,rn⟩ := (pos.1.1 r).mp hr
  have rs := ((dst.meet _ _ _ _ _ _ ip jq ms meet).2 _ rb).mpr
    ⟨((pos.1.2 _ _).mp rp).2.2,((pos.1.2 _ _).mp rq).2.2⟩
  have sd := (pos.1.1 _).mpr ⟨hs,fun eq => rn (big.order.antisymm _ _ rb big.bot_mem
    (eq ▸ rs) (big.bot_le _ rb))⟩
  exact ⟨a,s,(col _ _).mpr ⟨sd,m,ma,ms⟩,(pos.1.2 _ _).mpr ⟨hr,sd,rs⟩,
    meet_bounds_d pairs alg.order (src.meet _ _ _ _ _ _ ix jy ma meet)⟩

include big pos base src dst in
theoremₛ evaluate_column (ev : Bh_d pairs A R z B S z h)
    (lower : ∀ i x p y, ent i x f → ent i p g → ent x y h → M.mem p D → ent p y S)
    (ix : ent i x f) (ip : ent i p g) : ent x p h := by
  have le i x p y (u : ent i x f) (v : ent i p g) (w : ent x y h) : ent p y S := by
    by_cases eq : p = z
    · subst p
      exact big.bot_le _ (ev.function.output_mem_of_pairMember w)
    exact lower _ _ _ _ u v w ((pos.1.1 _).mpr ⟨dst.function.output_mem_of_pairMember v,eq⟩)
  obtain_dep ⟨n,neg⟩ := base.imp i o (src.function.input_mem_of_pairMember ix) base.bot_mem
  obtain_dep ⟨a,ha,na⟩ := src.function.2.2 _ neg.1
  obtain_dep ⟨q,_,nq⟩ := dst.function.2.2 _ neg.1
  obtain_dep ⟨y,hy,xy⟩ := ev.function.2.2 _ (src.function.output_mem_of_pairMember ix)
  obtain_dep ⟨d,hd,ad⟩ := ev.function.2.2 _ ha
  have pyn := ev.neg _ _ _ _ xy ad (src.neg _ _ _ _ ix na neg)
  have pq := dst.neg _ _ _ _ ip nq neg
  have hp := dst.function.output_mem_of_pairMember ip
  obtain_dep ⟨m,meet⟩ := big.meet y q hy pq.1
  obtain ⟨my,mq⟩ := meet_bounds_d pairs big.order meet
  have mz := big.toBoolean_d.disjoint_l pairs hy meet.1 pyn my
    (big.order.trans _ _ _ meet.1 pq.1 hd mq (le _ _ _ _ na nq ad))
  have yp := (big.toBoolean_d.neg_test_l pairs hy hp pq meet).mpr mz
  exact (big.order.antisymm _ _ hy hp yp (le _ _ _ _ ix ip xy)) ▸ xy


variable (other : Cba_d pairs X T c) (snd : Bh_d pairs X T c A R z m)
    (out : Bh_d pairs X T c B S z n)
    (mono : ∀ i j x, ent i x m → ent j x m → i = j)

include alg big pos base src dst inj other snd out mono in
theoremₛ join_columns
    (cross : ∀ i j x y p q r, ent i x f → ent i p g → ent j y m → ent j q n →
      M.mem p D → M.mem q D → M.mem r D → ent r p V → ent r q V →
      ∀ d, Meet_d pairs A R x y d → d ≠ z) :
    ∃ h, Bh_d pairs A R z B S z h ∧
      (∀ i x p, ent i x f → ent i p g → ent x p h) ∧
      ∀ j y q, ent j y m → ent j q n → ent y q h := by
  obtain_dep ⟨F,rl,rf⟩ := column_rules Z alg big pos base src dst inj
  obtain_dep ⟨G,rr,rg⟩ := column_rules Z alg big pos other snd out mono
  have joint : Cross_d pairs A R z D V F G := by
    intro x p y q xp yq r hr rp rq
    obtain_dep ⟨hp,i,ix,ip⟩ := (rl _ _).mp xp
    obtain_dep ⟨hq,j,jy,jq⟩ := (rr _ _).mp yq
    exact cross i j x y p q r ix ip jy jq hp hq hr rp rq
  obtain_dep ⟨h,fn,zero,meet,neg,lower⟩ := evaluate_in_model Z A R B S z D V b F G alg big
    pos.1 pos.2.2.1 (carrier_greatest Z big pos) rf rg joint
  have ev : Bh_d pairs A R z B S z h := ⟨fn,zero,meet,neg⟩
  refine ⟨h,ev,?_,?_⟩
  · exact fun _ _ _ ix ip => evaluate_column Z big pos base src dst ev
      (fun i x p y u v w hp => lower x p y (.inl ((rl _ _).mpr ⟨hp,i,u,v⟩)) w) ix ip
  exact fun _ _ _ jy jq => evaluate_column Z big pos other snd out ev
    (fun i x p y u v w hp => lower x p y (.inr ((rr _ _).mpr ⟨hp,i,u,v⟩)) w) jy jq

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
