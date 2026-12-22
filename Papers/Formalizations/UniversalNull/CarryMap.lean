import Formalizations.UniversalNull.CarriedDense
import Formalizations.UniversalNull.ChargedProjection
import Formalizations.UniversalNull.OpenPart

/-! Exact transfer of positive and full readings along a square. The embedding on the algebra of events only needs the finite operations. -/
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
variable (od : Cond_order_d M D V D) (alg : Cba_d pairs A R z)
    (hb : M.mem b D) (top : ∀ p, M.mem p D → ent p b V)
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
local_alias "atD" => extension_l M zf D V D
local_alias "interp" => fun {N₁ : Structure.{u}} (zz : N₁.Models ZFC) =>
  kpair_interpretation_l N₁ zz.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l zz)))
local_alias "valD" => Qval_d M D V D
local_alias "ezD" => preserves_zfc_l od Z
local_alias "chkD" => fun Ω (e : M.Domain → (atD Ω).Domain) =>
  ∀ x s, Check_d M b x s → Qval_d M D V D Ω s (e x)
open Samples.Average
variable (nt : NamedCharge_d M w D V b A R z t)
variable (op : Cond_order_d M P W P) (part : PositivePart_d M A R z C S)
    (left : Projection_d pairs C S P W f) (sec : Section_d pairs C S P W f I)
    (right : Projection_d pairs D V P W g) (sct : Section_d pairs D V P W g K)
    (fixed : Cba_d pairs B L o) (pp : PositivePart_d M B L o P W)
variable (ox : Cond_order_d M X T X) (hc : M.mem c X) (high : ∀ q, M.mem q X → ent q c T)
    (ba : Cba_d pairs Y H u) (inc : Inclusion_d pairs A R z Y H u h)
    (proj : Projection_d pairs X T D V j) (lift : Section_d pairs X T D V j l)
    (nu : NamedCharge_d M w X T c Y H u s)
    (nmap : Nmap_d M l t v) (agree : NamedAgreement_d M X T c v h s)

variable (M : Structure.{u}) in
set_predicate SameHits_d / sameHits_m (D V b t X T c s j h) in M :=
  ⟪∀ a y p q, entry_sat_l(a,y,h) → entry_sat_l(p,q,j) →
    (chargeAt_sat_l(X,T,c,s,y,p) ↔ chargeAt_sat_l(D,V,b,t,a,q))⟫

include hw od hb top onto nt ox hc high inc proj lift nu nmap agree in
theoremₛ same_hits : SameHits_d M D V b t X T c s j h := by
  have nv := mapped_state Z hw od ox proj hb top lift hc high nt nmap enum onto
  intro a y p q ay pq
  exact (agreement_at Z hw ox hc high inc nv enum onto nu agree
    (proj.1.input_mem_of_pairMember pq) ay).symm.trans
      (projection_hit Z hw od ox proj hb top lift hc high nt nmap enum onto pq)

include hw od alg hb top onto nt ox hc high ba inc proj lift nu in
theoremₛ carry_map (map : SameHits_d M D V b t X T c s j h)
    (xy : ent x y h) (pq : ent p q l) (keep : CarriesAt_d M D V b A R t x p) :
    CarriesAt_d M X T c Y H s y q := by
  have hx := inc.1.1.input_mem_of_pairMember xy
  obtain_dep ⟨n,neg⟩ := alg.imp _ _ hx alg.bot_mem
  obtain_dep ⟨m,_,nm⟩ := inc.1.1.2.2 _ neg.1
  apply carries_of_neg Z hw ox ba hc high enum onto nu (lift.1.output_mem_of_pairMember pq)
    (inc.1.1.output_mem_of_pairMember xy) (inc.2.2.2 _ _ _ _ xy nm neg)
  intro r hr rq hit
  obtain_dep ⟨d,hd,rd⟩ := proj.1.2.2 _ hr
  exact carries_neg Z od alg hb top enum onto nt keep hx neg hd
    ((lift.2.2 _ _ _ _ rd pq).mp rq) ((map _ _ _ _ nm rd).mp hit)

include hw od alg hb top onto nt ox hc high ba inc lift nu in
theoremₛ carry_reflect (map : SameHits_d M D V b t X T c s j h)
    (xy : ent x y h) (pq : ent p q l) (keep : CarriesAt_d M X T c Y H s y q) :
    CarriesAt_d M D V b A R t x p := by
  have hx := inc.1.1.input_mem_of_pairMember xy
  obtain_dep ⟨n,neg⟩ := alg.imp _ _ hx alg.bot_mem
  obtain_dep ⟨m,_,nm⟩ := inc.1.1.2.2 _ neg.1
  apply carries_of_neg Z hw od alg hb top enum onto nt (lift.1.input_mem_of_pairMember pq) hx neg
  intro d hd dp hit
  obtain_dep ⟨r,hr,dr⟩ := lift.1.2.2 _ hd
  have rd := lift.2.1 _ _ dr
  exact carries_neg Z ox ba hc high enum onto nu keep (inc.1.1.output_mem_of_pairMember xy)
    (inc.2.2.2 _ _ _ _ xy nm neg) hr ((lift.2.2 _ _ _ _ rd pq).mpr dp)
    ((map _ _ _ _ nm rd).mpr hit)


include hw od alg hb top onto nt op part left sec right sct proj lift in
theoremₛ read_after_map (truth : TruthOn_d M D V b I K t)
    (map : SameHits_d M D V b t X T c s j h) (ix : ent i x I) (ip : ent i p K)
    (xy : ent x y h) (pq : ent p q l) (hr : M.mem r X) :
    ChargeAt_d M X T c s y r ↔ ent r q T := by
  obtain_dep ⟨d,hd,rd⟩ := proj.1.2.2 _ hr
  exact (map _ _ _ _ xy rd).trans ((truth_exact Z hw od alg hb top enum onto nt op part
    left sec right sct truth ix ip hd).trans (lift.2.2 _ _ _ _ rd pq).symm)

include hw od alg hb top onto nt op part left sec right sct ox proj lift in
theoremₛ reading_unique (stage : BooleanStage_d pairs X T) (truth : TruthOn_d M D V b I K t)
    (map : SameHits_d M D V b t X T c s j h) (ix : ent i x I) (ip : ent i p K)
    (xy : ent x y h) (pq : ent p q l) (ha : M.mem a X)
    (new : ∀ r, M.mem r X → (ChargeAt_d M X T c s y r ↔ ent r a T)) : q = a := by
  have hq := lift.1.output_mem_of_pairMember pq
  have eq r (hr : M.mem r X) := (read_after_map Z hw od alg hb top enum onto nt op part left sec right sct
    proj lift truth map ix ip xy pq hr).symm.trans (new r hr)
  obtain_dep ⟨_,_,_,B,ps⟩ := stage
  exact B.order.antisymm _ _ ((ps.1 _).mp hq).1 ((ps.1 _).mp ha).1
    ((ps.2 _ _).mp ((eq q hq).mp (ox.refl _ hq))).2.2
    ((ps.2 _ _).mp ((eq a ha).mpr (ox.refl _ ha))).2.2

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
