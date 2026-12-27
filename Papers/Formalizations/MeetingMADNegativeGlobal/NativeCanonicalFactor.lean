import Formalizations.MeetingMADNegativeGlobal.NativeDiamondReflection
import YesMetaZFC.Model.Forcing.Maximum.Bounded
import LaverProperty

namespace Formalizations.MeetingMADNegativeGlobal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => pairing Z
local_alias "kp" => ZF.modelsKP zf

include Z in
/-- Any nonempty definable class has a Jensen least element in V=L.
We choose within an actual initial set, not by an external wellorder. -/
theorem jensen_least_schema (vl : M.SatisfiesSentence Axioms.vl_axiom)
    {n : Nat} (φ : UnarySchema n) (η : Env M n) (hex : ∃ x, φ.denote η x) :
    ∃ x, φ.denote η x ∧ ∀ y, φ.denote η y → y = x ∨ Js_lt_d x y := by
  obtain ⟨f,hf⟩ := hex
  let K := ZF.models_kpi_l zf
  have all : ∀ x : M.Domain, L_d x := (vl_sat_l kp (fun _ => f)).mp
    ((Structure.satisfiesSentence_iff M Axioms.vl_axiom).mp vl (fun _ => f))
  obtain ⟨A,_,initial⟩ := js_initial_exists_l K (all f)
  obtain ⟨D,cut⟩ := ZF.separation_exists_d zf φ η A
  by_cases ex : ∃ x, M.mem x D
  · obtain ⟨d,hm,min⟩ := js_min_l K (fun x _ => all x) ex
    have hd := (cut d).mp hm
    have df := (initial.2 d).mp hd.1
    refine ⟨d,hd.2,?_⟩
    intro g hg
    rcases js_compare_l K (all f) (all g) with eq | fg | gf
    · exact .inr (eq ▸ df)
    · exact .inr (js_trans_l K df fg)
    · exact (min g ((cut g).mpr ⟨(initial.2 g).mpr gf,hg⟩)).imp Eq.symm id
  · refine ⟨f,hf,?_⟩
    intro g hg
    rcases js_compare_l K (all f) (all g) with eq | fg | gf
    · exact .inl eq.symm
    · exact .inr fg
    · exact (ex ⟨g,(cut g).mpr ⟨(initial.2 g).mpr gf,hg⟩⟩).elim

namespace StageFactor
variable (θ : UnarySchema 8)

/- Six name parameters: omega, arity, grid, width, current stage,
and the actual decoded input graph. Output order T,A,t. -/
noncomputable def env6 (B cw ck cW ch ca r : M.Domain) : Env M 6 :=
  ((((((Definable.nilEnv B).push cw).push ck).push cW).push ch).push ca).push r

noncomputable def carrier : UnarySchema 7 := ⟨.existsE θ.code⟩
noncomputable def relation : UnarySchema 6 := ⟨.existsE (carrier θ).code⟩

/-- Local totality is a model-theoretic fact about the formula with
six arbitrary parameter values. It will be proved by the rich/fallback
definition, even in a predecessor which does not satisfy CH. -/
def Total : Prop :=
  ∀ (N : Structure.{u}), N.Models ZFC → ∀ η : Env N 6,
    ∃ T A t, θ.denote ((η.push T).push A) t

include Z in
theorem force_names {B R : M.Domain} (O : Cond_order_d M B R B)
    (total : Total.{u} θ) (η : Env M 6)
    (hn : ∀ i, Name_d M B (η.bound i)) :
    ∃ A T t, Name_d M B A ∧ Name_d M B T ∧ Name_d M B t ∧
      ∀ p, M.mem p B → p ≠ B → Forces_d M B R B θ.code.erase
        (((η.push T).push A).push t) p := by
  have ex N (C : N.Models ZFC) (ν : Env N 6) :
      Formula.satisfies ν (.existsE (relation θ).code.erase) := by
    simpa only [relation,carrier,schema_eval,Formula.satisfies_exists_iff] using total N C ν
  obtain_dep ⟨T,nt,_,mT⟩ := maximum_l O Z (relation θ) η hn
  have nT : ∀ i, Name_d M B ((η.push T).bound i) := Fin.cases nt hn
  obtain_dep ⟨A,na,_,mA⟩ := maximum_l O Z (carrier θ) (η.push T) nT
  have nA : ∀ i, Name_d M B (((η.push T).push A).bound i) := Fin.cases na nT
  obtain_dep ⟨t,nh,_,mt⟩ := maximum_l O Z θ ((η.push T).push A) nA
  refine ⟨A,T,t,na,nt,nh,?_⟩
  intro p hp nz
  have h := forces_valid_l O Z (.existsE (relation θ).code.erase)
    (by simpa only [Definitional.Formula.FreeClosed] using (relation θ).code.closed) ex η hn hp nz
  exact (mt p hp nz).mp ((mA p hp nz).mp ((mT p hp nz).mp h))

variable (I : kpair_convention_l.Interpretation M) (θ : UnarySchema 8) in
set_predicate CandidateNames_d / candidateNames_m (B R cw ck cW ch ca r A T t) in M using I, θ :=
  ⟪name_sat_l(B,A) ∧ name_sat_l(B,T) ∧ name_sat_l(B,t) ∧
    force_all_anchor_sat_l[⟨θ.code.erase,θ.code.closed⟩]
      (rowₛ[t, A, T, r, ca, ch, cW, ck, cw ] , B, R, B)⟫

variable (I : kpair_convention_l.Interpretation M) (θ : UnarySchema 8) in
set_predicate PackedNames_d / packedNames_m (B R cw ck cW ch ca r p) in M using I,θ :=
  ⟪∃ A T t q, kpair_sat_l(q,T,t) ∧ kpair_sat_l(p,A,q) ∧
    candidateNames_sat_l(B,R,cw,ck,cW,ch,ca,r,A,T,t)⟫

variable (I : kpair_convention_l.Interpretation M) (K : M.Models KP) (θ : UnarySchema 8) in
set_predicate LeastNames_d / leastNames_m (B R cw ck cW ch ca r p) in M using I,K,θ :=
  ⟪PackedNames_d(B,R,cw,ck,cW,ch,ca,r,p) ∧ ∀ q, PackedNames_d(B,R,cw,ck,cW,ch,ca,r,q) →
    Formula.satisfies_extensionalEq_iff_eq(q,p) ∨ js_less_formula_l(p,q)⟫

theorem candidates_iff {B R cw ck cW ch ca r A T t : M.Domain} :
    CandidateNames_d θ B R cw ck cW ch ca r A T t ↔
      Name_d M B A ∧ Name_d M B T ∧ Name_d M B t ∧
      ∀ p, M.mem p B → p ≠ B → Forces_d M B R B θ.code.erase
        ((((env6 B cw ck cW ch ca r).push T).push A).push t) p := by
  let η : Env M 9 := ⟨Surface.sp_cons t (Surface.sp_cons A (Surface.sp_cons T (Surface.sp_cons r
    (Surface.sp_cons ca (Surface.sp_cons ch (Surface.sp_cons cW (Surface.sp_cons ck (Surface.sp_cons cw Fin.elim0)))))))),
    fun _ => B⟩
  have eq : η = (((env6 B cw ck cW ch ca r).push T).push A).push t := by
    rw [Env.mk.injEq]
    exact ⟨funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
      (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i)))))))))),rfl⟩
  simp only [CandidateNames_d]
  rw [← eq]

include Z in
theorem least_names_exists (vl : M.SatisfiesSentence Axioms.vl_axiom)
    {B R cw ck cW ch ca r : M.Domain}
    (O : Cond_order_d M B R B) (total : Total.{u} θ)
    (hn : ∀ i, Name_d M B ((env6 B cw ck cW ch ca r).bound i)) :
    ∃ p, LeastNames_d θ B R cw ck cW ch ca r p := by
  obtain_dep ⟨A,T,t,na,nt,nh,force⟩ := force_names Z θ O total (env6 B cw ck cW ch ca r) hn
  obtain_dep ⟨q,key⟩ := pairs.total T t
  obtain_dep ⟨p,key'⟩ := pairs.total A q
  let ψ : UnarySchema 8 := { code := closedₛ[by exact packedNames_m_freeClosed _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl] packedNames_m θ (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  let env := ((((((((Definable.nilEnv B).push B).push R).push cw).push ck).push cW).push ch).push ca).push r
  have read x : ψ.denote env x ↔ PackedNames_d θ B R cw ck cW ch ca r x := by
    simp only [ψ,schema_eval,packedNames_sat_l θ Z.1]
    rfl
  have exist := (read p).mpr ⟨A,T,t,q,key,key',(candidates_iff θ).mpr ⟨na,nt,nh,force⟩⟩
  obtain ⟨v,hv,least⟩ := jensen_least_schema Z vl ψ env ⟨p,exist⟩
  exact ⟨v,(read v).mp hv,fun y hy => least y (read y |>.mpr hy)⟩

include Z in
theorem least_names_unique {B R cw ck cW ch ca r p q : M.Domain}
    (h : LeastNames_d θ B R cw ck cW ch ca r p)
    (h' : LeastNames_d θ B R cw ck cW ch ca r q) : p = q := by
  let K := ZF.models_kpi_l zf
  rcases h.2 q h'.1 with eq | pq
  · exact eq.symm
  rcases h'.2 p h.1 with eq | qp
  · exact eq
  exact (js_irrefl_l K p (js_trans_l K pq qp)).elim

#print axioms jensen_least_schema
#print axioms force_names
#print axioms candidates_iff
#print axioms least_names_exists
#print axioms least_names_unique
end StageFactor
end Formalizations.MeetingMADNegativeGlobal
