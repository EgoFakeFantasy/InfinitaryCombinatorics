import Formalizations.UniversalNull.SettledLabel
import Formalizations.UniversalNull.BirthSupport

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
open Forest RandomInput Insertion
variable {Φ Ψ Λ Φ' Ψ' Λ' Z₀ Z₁ : M.Domain}
variable (ord : Cond_order_d M e J e) (mark : MarkRelation_d M v V b k P s B W e J μ)
    {Δ : M.Domain → Prop} (gen : Generic_d M e J e Δ)
variable (os : Cond_order_d M s R s) (ms : M.mem a s)

include Z ord mark gen in
theoremₛ uniform_seen (ha : M.mem a s) (sub : M.MemberSubset Q P)
    (hits : ∀ x, M.mem x Q → Seen M μ x a Δ) :
    ∃ p, Δ p ∧ ∀ x, M.mem x Q → SettledLabel_d M v V b B W e J k x a p := by
  obtainₛ E,cut := ⟪p ∈ e | (∀ x ∈ Q, settledLabel_sat_l(v,V,b,B,W,e,J,k,x,a,p)) ∨
    ∃ x ∈ Q, ∀ r ∈ e, entry_sat_l(r,p,J) → ¬ atLabel_sat_l(μ,x,a,r)⟫
  obtain_dep ⟨z,gz⟩ := gen.inhabited
  obtain_dep ⟨p,gp,pe⟩ := gen.meets _ gz E (by
    intro q hq
    by_cases ok : ∀ x, M.mem x Q → SettledLabel_d M v V b B W e J k x a q
    · exact ⟨q,below_refl_l ord hq.1 hq.2.1,(cut _).mpr ⟨hq.1,.inl ok⟩⟩
    apply Classical.byContradiction
    intro none
    apply ok
    intro x hx r hr rq
    apply Classical.byContradiction
    intro bad
    exact none ⟨r,⟨hr,proper Z hr,rq⟩,(cut _).mpr ⟨hr,.inr ⟨x,hx,fun t ht tr at' =>
      bad ⟨t,ht,tr,(mark _ (sub _ hx) _ ha _ ht).mp at'⟩⟩⟩⟩)
  refine ⟨p,gp,?_⟩
  rcases ((cut _).mp pe).2 with good | ⟨x,hx,bad⟩
  · exact good
  obtain_dep ⟨r,gr,lab⟩ := hits _ hx
  obtain_dep ⟨y,gy,yp,yr⟩ := gen.directed _ _ gp gr
  have hy := (gen.proper _ gy).1
  obtain_dep ⟨m,hm,l,hl,ml,rl,law⟩ := (mark _ (sub _ hx) _ ha _ (gen.proper _ gr).1).mp lab
  exact (bad _ hy yp ((mark _ (sub _ hx) _ ha _ hy).mpr
    ⟨m,hm,l,hl,ml,ord.trans _ _ _ hy (gen.proper _ gr).1 hl yr rl,law⟩)).elim

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate CarriesLabel_d / carriesLabel_m (w P s R v V b B W e J p U q) in M using I₀ :=
  ⟪p ∈ e ∧ ∃ k ∈ w, ∃ a ∈ s, entry_sat_l(a,q,R) ∧
    ∀ y ∈ U, ∃ x ∈ P, Prefix.unary_sat_l(w,k,x,y) ∧ settledLabel_sat_l(v,V,b,B,W,e,J,k,x,a,p)⟫

include ord mark gen in
theoremₛ uniform_label (hk : M.mem k w) (ha : M.mem a s) (aq : ent a q R)
    (key : ∀ y, M.mem y U → ∃ x, M.mem x P ∧ Prefix.Unary_d pairs w k x y ∧ Seen M μ x a Δ)
    (hw : M.IsOmega w) (py : pow P w) :
    ∃ p, Δ p ∧ CarriesLabel_d pairs w P s R v V b B W e J p U q := by
  obtainₛ Q,read := ⟪x ∈ P | ∃ y ∈ U, Prefix.unary_sat_l(w,k,x,y)⟫ using pairs
  have sub : M.MemberSubset Q P := fun x h => ((read _).mp h).1
  obtain_dep ⟨p,gp,all⟩ := uniform_seen Z ord mark gen ha sub (by
    intro x hx
    obtain_dep ⟨xp,y,hy,xy⟩ := (read _).mp hx
    obtain_dep ⟨x',hp,x'y,seen⟩ := key _ hy
    obtain ⟨_,rfl⟩ := Prefix.unary_decode Z hw py hk hk xp hp xy x'y
    exact seen)
  refine ⟨p,gp,(gen.proper _ gp).1,k,hk,a,ha,aq,?_⟩
  intro y hy
  obtain_dep ⟨x,hx,xy,_⟩ := key _ hy
  exact ⟨x,hx,xy,all _ ((read _).mpr ⟨hx,y,hy,xy⟩)⟩

include ord in
theoremₛ carry_stronger (hp : M.mem p e) (pq : ent p q J)
    (lab : CarriesLabel_d pairs w P s R v V b B W e J q U t) :
    CarriesLabel_d pairs w P s R v V b B W e J p U t := by
  obtain_dep ⟨hq,k,hk,a,ha,at',law⟩ := lab
  refine ⟨hp,k,hk,a,ha,at',?_⟩
  intro y hy
  obtain_dep ⟨x,hx,xy,hit⟩ := law _ hy
  exact ⟨x,hx,xy,fun r hr rp => hit r hr (ord.trans _ _ _ hr hp hq rp pq)⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
