import Formalizations.UniversalNull.TwinGrid
import Formalizations.UniversalNull.TwinProjection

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
open Insertion
variable (first : Projection_d pairs s R I T f)
    (second : Projection_d pairs v R I T g)
variable (oi : Cond_order_d M I T I) (os : Cond_order_d M s R s) (ov : Cond_order_d M v R v)
    (grid : TwinGrid_d pairs s v R I T f g C K P Q N)
    (inc : fn E I v)
    (adj : ∀ a i j b, ent a i g → ent j b E → (ent a b R ↔ ent i j T))
    (copies : M.IsSetBijectionFromTo pairs F s t)
    (iso : ∀ p, M.mem p s → ∀ q, M.mem q s → ∀ x y, ent p x F → ent q y F → (ent p q R ↔ ent x y R))

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate PresentsTwins_d / presentsTwins_m (s t u v R F C K P Q N W) in M using I₀ :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(W,C,u) ∧
    (∀ x y a b, entry_sat_l(x,a,W) → entry_sat_l(y,b,W) → entry_sat_l(x,y,K) → entry_sat_l(a,b,R)) ∧
    (∀ a ∈ u, ∀ b ∈ v, (∀ x y, entry_sat_l(x,y,W) → entry_sat_l(y,a,R) → entry_sat_l(y,b,R)) →
      entry_sat_l(a,b,R)) ∧
    ∀ x a, entry_sat_l(x,a,W) →
      (∀ p, entry_sat_l(x,p,P) → ∀ y ∈ s, (entry_sat_l(a,y,R) ↔ entry_sat_l(p,y,R))) ∧
      (∀ q, entry_sat_l(x,q,Q) → ∀ y z, entry_sat_l(y,z,F) → z ∈ t →
        (entry_sat_l(a,z,R) ↔ entry_sat_l(q,y,R))) ∧
      ∀ r, entry_sat_l(x,r,N) → ∀ y ∈ v, (entry_sat_l(a,y,R) ↔ entry_sat_l(r,y,R))⟫

variable (present : PresentsTwins_d pairs s t u v R F C K P Q N W)
include first second ov grid adj copies present in
theoremₛ twin_support_pair (hp : M.mem p s) (_hq : M.mem q s)
    (qr : ent q r F) (pi : ent p i f) (qj : ent q j f)
    (ix : ent i x E) (jy : ent j y E) (hz : M.mem z v)
    (zx : ent z x R) (zy : ent z y R) :
    ∃ l, M.mem l u ∧ ent l p R ∧ ent l r R ∧
      ∀ d, M.mem d v → ent d z R → ∃ m, M.mem m u ∧ ent m l R ∧ ent m d R := by
  obtain_dep ⟨a,ha,za⟩ := second.1.2.2 z hz
  obtain_dep ⟨p',_,leP,pa⟩ := first.2.2.2 _ _ pi a ha ((adj _ _ _ _ za ix).mp zx)
  obtain_dep ⟨q',_,leQ,qa⟩ := first.2.2.2 _ _ qj a ha ((adj _ _ _ _ za jy).mp zy)
  obtain_dep ⟨c,hc,cp,cq,cz⟩ := grid.2.2.2.2 _ _ _ _ pa qa za
  obtain_dep ⟨l,hl,cl⟩ := present.1.2.2 c hc
  obtain ⟨left,right,_⟩ := present.2.2.2 c l cl
  refine ⟨l,hl,(left _ cp _ hp).mpr leP,
    (right _ cq _ _ qr (copies.1.1.output_mem_of_pairMember qr)).mpr leQ,?_⟩

  intro d hd dz
  obtain_dep ⟨a',ha',le,ad⟩ := grid.2.2.1.2.2.2 _ _ cz _ hd dz
  obtain_dep ⟨m,hm,am⟩ := present.1.2.2 _ ha'
  exact ⟨m,hm,present.2.1 _ _ _ _ am cl le,
    ((present.2.2.2 _ _ am).2.2 _ ad _ hd).mpr (ov.refl d hd)⟩

include first grid inc adj copies present in
theoremₛ twin_restrict
    (trans : ∀ x y z, M.mem x u → M.mem y u → (M.mem z s ∨ M.mem z t) → ent x y R → ent y z R → ent x z R) (hp : M.mem p s) (pq : ent p q F)
    (pi : ent p i f) (iy : ent i y E) (ha : M.mem a u)
    (side : ent a p R ∨ ent a q R) : ent a y R := by
  apply present.2.2.1 a ha y (inc.output_mem_of_pairMember iy)
  intro c b cb ba
  have hc := present.1.input_mem_of_pairMember cb
  obtain_dep ⟨z,_,cz⟩ := grid.1.1.2.2 _ hc
  obtain_dep ⟨r,_,cr⟩ := grid.2.1.1.2.2 _ hc
  obtain_dep ⟨d,_,cd⟩ := grid.2.2.1.1.2.2 _ hc
  obtain_dep ⟨j,zj,rj,dj⟩ := grid.2.2.2.1 _ _ _ _ cz cr cd
  obtain ⟨left,right,base⟩ := present.2.2.2 _ _ cb
  apply (base _ cd _ (inc.output_mem_of_pairMember iy)).mpr
  apply (adj _ _ _ _ dj iy).mpr
  have hb := present.1.output_mem_of_pairMember cb
  rcases side with one|two
  · exact first.2.2.1 _ _ _ _ zj pi ((left _ cz p hp).mp (trans _ _ _ hb ha (.inl hp) ba one))
  have hq := copies.1.1.output_mem_of_pairMember pq
  exact first.2.2.1 _ _ _ _ rj pi
    ((right _ cr _ _ pq hq).mp (trans _ _ _ hb ha (.inr hq) ba two))


include first second ov grid inc adj copies iso present in
theoremₛ grid_projection (sys : Fibres M B R B D S) (hs : M.mem s D) (ht : M.mem t D)
    (hu : M.mem u D) :
    ∃ G, TwinProjection_d pairs s t u v R F G ∧
      (∀ p y, ent p y G ↔ ∃ i, ent p i f ∧ ent i y E) ∧
      ∀ p, M.mem p s → (∀ x, M.mem x s → ent x p R) →
        ∀ y, ent p y G → ∀ x, M.mem x v → ent x y R := by
  obtainₛ G,fg,comp := ⟪E ∘ f⟫ via first.1, inc
  have law p y : ent p y G ↔ ∃ i, ent p i f ∧ ent i y E :=
    (comp p y).trans ⟨And.right,fun h => ⟨by
      obtain_dep ⟨i,pi,_⟩ := h
      exact first.1.input_mem_of_pairMember pi,h⟩⟩
  refine ⟨G,⟨copies,fg,iso,?_,?_⟩,law,?_⟩
  · intro p hp q y pq py a ha side
    obtain_dep ⟨i,pi,iy⟩ := (law p y).mp py
    refine twin_restrict Z first grid inc adj copies present ?_ hp pq pi iy ha side
    intro x y z hx hy hz
    have h : M.mem z B := hz.elim (fun h => (sys.inside _ hs _ h).1) (fun h => (sys.inside _ ht _ h).1)
    exact sys.order.trans _ _ _ (sys.inside _ hu _ hx).1 (sys.inside _ hu _ hy).1 h

  · intro p hp q hq r x y qr px qy z hz zx zy
    obtain_dep ⟨i,pi,ix⟩ := (law p x).mp px
    obtain_dep ⟨j,qj,jy⟩ := (law q y).mp qy
    exact twin_support_pair Z first second ov grid adj copies present hp hq qr pi qj ix jy hz zx zy
  intro p _ high y py x hx
  obtain_dep ⟨j,pj,jy⟩ := (law p y).mp py
  obtain_dep ⟨i,hi,xi⟩ := second.1.2.2 x hx
  obtain_dep ⟨q,hq,qi⟩ := first.2.1 i hi
  exact (adj _ _ _ _ xi jy).mpr (first.2.2.1 _ _ _ _ qi pj (high _ hq))

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
