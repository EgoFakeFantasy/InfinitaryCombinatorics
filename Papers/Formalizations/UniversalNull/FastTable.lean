import Formalizations.UniversalNull.PreparationReading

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

section
variable (M : Structure.{u})
set_predicate Answer_d / answer_m (H n i q) in M :=
  ⟪∃ t, kpair_sat_l(t,n,i) ∧ entry_sat_l(t,q,H)⟫
set_predicate Says_d / says_m (d R H n i p) in M :=
  ⟪∃ q ∈ d, entry_sat_l(p,q,R) ∧ Answer_d(H,n,i,q)⟫
set_predicate Total_d / total_m (w e R C) in M :=
  ⟪(∀ n ∈ w, ∀ p ∈ e, ∃ q ∈ e, entry_sat_l(q,p,R) ∧ ∃ i ∈ w, Answer_d(C,n,i,q)) ∧
    ∀ p ∈ e, ∀ n ∈ w, ∀ i ∈ w, ∀ j ∈ w,
      Says_d(e,R,C,n,i,p) → Says_d(e,R,C,n,j,p) → Formula.satisfies_extensionalEq_iff_eq(i,j)⟫
end

include Z in
theoremₛ graph_values {Γ : M.Domain → Prop} (_ord : Cond_order_d M e R z)
    (generic : Generic_d M e R z Γ) (nz : ∀ p, M.mem p e → p ≠ z)
    (tot : Total_d M w e R C) (hn : M.mem n w) :
    (∃ i, M.mem i w ∧ ∃ p, Γ p ∧ Answer_d M C n i p) ∧
      ∀ i j, M.mem i w → M.mem j w → (∃ p, Γ p ∧ Answer_d M C n i p) →
        (∃ p, Γ p ∧ Answer_d M C n j p) → i = j := by
  obtain_dep ⟨b,hb⟩ := generic.inhabited
  obtainₛ E,cut := ⟪p ∈ e | ∃ i ∈ w, answer_sat_l(C,n,i,p)⟫
  obtain_dep ⟨p,gp,ep⟩ := generic.meets b hb E (by
    intro q hq
    obtain_dep ⟨r,hr,rq,yes⟩ := tot.1 n hn q hq.1
    exact ⟨r,⟨hr,nz r hr,rq⟩,(cut r).mpr ⟨hr,yes⟩⟩)
  obtain_dep ⟨_,i,hi,yes⟩ := (cut p).mp ep
  refine ⟨⟨i,hi,p,gp,yes⟩,?_⟩
  rintro j k hj hk ⟨q,gq,jq⟩ ⟨u,gu,ku⟩
  obtain_dep ⟨r,gr,rq,ru⟩ := generic.directed q u gq gu
  exact tot.2 r (generic.proper r gr).1 n hn j hj k hk
    ⟨q,(generic.proper q gq).1,rq,jq⟩ ⟨u,(generic.proper u gu).1,ru,ku⟩

include Z in
theoremₛ image_answers {N : Structure.{u}} (Z' : N.Models ZFC)
    (j : M.Domain → N.Domain) (inj : Function.Injective j)
    (full : ∀ x y, N.mem y (j x) ↔ ∃ a, M.mem a x ∧ j a = y) :
    Answer_d N (j H) (j n) (j i) (j q) ↔ Answer_d M H n i q := by
  have edge := image_entry_iff_l j inj full (KP.exists_pair kp) Z'.1
  constructor
  · rintro ⟨v,pair,vq⟩
    obtain_dep ⟨t,tp⟩ := (pairs).total n i
    have eq := kpair_unique_l N Z'.1 pair (image_kpair_l j full tp)
    exact ⟨t,tp,(edge t q H).mpr (eq ▸ vq)⟩
  rintro ⟨t,pair,tq⟩
  exact ⟨j t,image_kpair_l j full pair,(edge t q H).mp tq⟩

include Z in
theoremₛ evaluate_function {N : Structure.{u}} (Z' : N.Models ZFC)
    (j : M.Domain → N.Domain) (inj : Function.Injective j)
    (full : ∀ x y, N.mem y (j x) ↔ ∃ a, M.mem a x ∧ j a = y)
    {Γ : M.Domain → Prop} {G : N.Domain} (gs : ∀ v, N.mem v G ↔ ∃ q, Γ q ∧ j q = v)
    (ord : Cond_order_d M e R z) (generic : Generic_d M e R z Γ)
    (nz : ∀ p, M.mem p e → p ≠ z) (tot : Total_d M w e R C) :
    ∃ g, N.IsSetFunctionFromTo (pairing Z') g (j w) (j w) ∧ ∀ n i, M.mem n w → M.mem i w →
      (Entry_d N (j n) (j i) g ↔ ∃ p, Γ p ∧ Answer_d M C n i p) := by
  let W := j w
  let H := j C
  have read n i : (∃ q, N.mem q G ∧ Answer_d N H (j n) (j i) q) ↔
      ∃ p, Γ p ∧ Answer_d M C n i p := by
    constructor
    · rintro ⟨v,hv,yes⟩
      obtain_dep ⟨p,gp,rfl⟩ := (gs v).mp hv
      exact ⟨p,gp,(image_answers Z Z' j inj full).mp yes⟩
    rintro ⟨p,gp,yes⟩
    exact ⟨j p,(gs _).mpr ⟨p,gp,rfl⟩,(image_answers Z Z' j inj full).mpr yes⟩
  obtainₛ g,ff,law := ⟪x ∈ W ↦ y ∈ W | y ∈ W ∧ ∃ p ∈ G, answer_sat_l(H,x,y,p)⟫ using (pairing Z')
  case total =>
    intro x hx
    obtain_dep ⟨n,hn,rfl⟩ := (full w x).mp hx
    obtain_dep ⟨i,hi,get⟩ := (graph_values Z ord generic nz tot hn).1
    exact ⟨j i,(full w _).mpr ⟨i,hi,rfl⟩,(read n i).mpr get⟩
  case unique =>
    rintro x hx y v ⟨hy,a⟩ ⟨hv,b⟩
    obtain_dep ⟨n,hn,rfl⟩ := (full w x).mp hx
    obtain_dep ⟨i,hi,rfl⟩ := (full w y).mp hy
    obtain_dep ⟨l,hl,rfl⟩ := (full w v).mp hv
    exact congrArg j ((graph_values Z ord generic nz tot hn).2 i l hi hl
      ((read n i).mp a) ((read n l).mp b))
  refine ⟨g,ff,?_⟩
  intro n i hn hi
  exact (law (j n) (j i)).trans ⟨fun h => (read n i).mp h.2.2,
    fun h => ⟨(full w _).mpr ⟨n,hn,rfl⟩,(full w _).mpr ⟨i,hi,rfl⟩,(read n i).mpr h⟩⟩

variable {Ω : M.Domain → Prop}
variable (prep : Prepared pairs w a B R D S) (gen : Generic_d M B R B Ω)
local_alias "target" => extension_l M (ZFC.models_zf_l Z) B R B Ω
local_alias "loc" => extension_l M (ZFC.models_zf_l Z) e V e (fun p => M.mem p e ∧ Ω p)
variable (gb : Ω b) (ι : M.Domain → (target).Domain)
variable (chk : ∀ x t, Check_d M b x t → Qval_d M B R B Ω t (ι x))
variable (full : ∀ x y, (target).mem y (ι x) ↔ ∃ i, M.mem i x ∧ ι i = y)
variable (inj : Function.Injective ι)
local_alias "ez" => preserves_zfc_l prep.sys.order Z gen

include prep gen gb chk full inj in
theoremₛ read_function (he : M.mem e D) (hit : ∃ p, M.mem p e ∧ Ω p)
    (tot : Total_d M w e R C) :
    ∃ g, (target).IsSetFunctionFromTo (pairing ez) g (ι w) (ι w) ∧ ∀ n i, M.mem n w → M.mem i w →
      (Entry_d (target) (ι n) (ι i) g ↔ ∃ p, (M.mem p e ∧ Ω p) ∧ Answer_d M C n i p) := by
  obtain_dep ⟨G,gs,_⟩ := Generic_d.value_set_l zf prep.sys.order gen ι
    (fun x => (gval_check_map_l prep.sys.order zf gen gb ι chk x (ι x)).mpr rfl)
  let E := ι e
  have zz := ez
  obtainₛ T,cut := ⟪q ∈ G | q ∈ E⟫
  refine evaluate_function Z ez ι inj full (G := T) ?_ (prep.sys.localOrder he)
    (prep.sys.local_generic Z he gen hit) (fun p hp => (prep.sys.inside e he p hp).2) tot
  intro v
  rw [cut]
  constructor
  · rintro ⟨gv,hp⟩
    obtain_dep ⟨p,gp,rfl⟩ := (gs v).mp gv
    exact ⟨p,⟨(image_member_l ι inj full).mp hp,gp⟩,rfl⟩
  rintro ⟨p,⟨hp,gp⟩,rfl⟩
  exact ⟨(gs _).mpr ⟨p,gp,rfl⟩,(image_member_l ι inj full).mpr hp⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
