import Formalizations.UniversalNull.RandomName

/-! Identify the regular open value of compact membership. Countability
is used only to put a generic through an arbitrary positive difference. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}
variable {A B E F G H I J K L S U W Y z : M.Domain}

open YesMetaZFC.SetTheory.Internal
variable {C : M.Domain}
variable (hw : M.IsOmega w) (random : Full_d pairs w P D V)
include hw random

theoremₛ measurable_closed (closed : Closed_d M w P K) : Meas_d pairs w P K := by
  obtainₛ U,diff := ⟪x ∈ P | x ∉ K⟫
  have py := random.2.1.1
  apply meas_diff Z hw py (meas_open Z hw py (open_of_clopen (CantorMass.full hw P)))
    (meas_open Z hw py (closed_complement closed diff))
  intro x
  exact ⟨fun h => ⟨closed.1 x h,fun hu => ((diff x).mp hu).2 h⟩,
    fun h => Classical.byContradiction fun n => h.2 ((diff x).mpr ⟨h.1,n⟩)⟩

theoremₛ all_filters (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (closed : Closed_d M w P K) (hp : M.mem p D) :
    Almost_d pairs w P p K ↔ ∀ Ω, Generic_d M D V D Ω → Ω p → Ω K := by
  have inc := random.2.1.2.2.2.1
  have py := random.2.1.1
  have mp := ((random.1 p).mp hp).1
  have common {Ω} (gen : Generic_d M D V D Ω) {a b} (ga : Ω a) (gb : Ω b) :
      ∃ r, M.mem r D ∧ M.MemberSubset r a ∧ M.MemberSubset r b := by
    obtain_dep ⟨r,gr,ra,rb⟩ := gen.directed a b ga gb
    have hr := (gen.proper r gr).1
    exact ⟨r,hr,(inc r hr a (gen.proper a ga).1).mp ra,
      (inc r hr b (gen.proper b gb).1).mp rb⟩
  have disj {r} (hr : M.mem r D) (miss : ∀ x, M.mem x r → ¬ M.mem x K)
      (le : Almost_d pairs w P r K) : False := by
    obtain ⟨mr,nr⟩ := (random.1 r).mp hr
    exact nr ((almost_null Z mr.1 (Y := K) (A := r)
      (fun x => ⟨fun h => ⟨h,miss x h⟩,And.left⟩)).mp le)
  constructor
  · intro le Ω gen gp
    rcases generic_closed Z hw random gen closed with yes | ⟨Y,gy,n,_,sep⟩
    · exact yes
    obtain_dep ⟨r,hr,rp,ry⟩ := common gen gp gy
    exact (disj hr (fun x hx hk => sep x (ry x hx) x hk (fun _ _ => Iff.rfl))
      (almost_trans Z hw py (almost_incl Z hw P rp) le)).elim
  intro all
  obtainₛ B,diff := ⟪x ∈ p | x ∉ K⟫
  apply (almost_null Z mp.1 diff).mpr
  apply Classical.byContradiction
  intro big
  have hb := (random.1 B).mpr ⟨meas_diff Z hw py mp (measurable_closed Z hw random closed) diff,big⟩
  obtain_dep ⟨Ω,gen,gb⟩ := internal_generic_l random.2.2.1 enum onto hb
    (fun e => KP.mem_irrefl_d kp D (e ▸ hb))
  have gp := gen.upward B p gb hp ((inc B hb p hp).mpr (fun x h => ((diff x).mp h).1))
  obtain_dep ⟨r,hr,rb,rk⟩ := common gen gb (all Ω gen gp)
  exact disj hr (fun x h => ((diff x).mp (rb x h)).2) (almost_incl Z hw P rk)

omit hw random
def treeTest : Formula 1 3 := inTree_m (.bound 2) (.bound 1) .newest

theorem treeClosed : treeTest.FreeClosed := inTree_m_freeClosed (.bound 2 : Term 3) (.bound 1) .newest rfl rfl rfl

variable (M : Structure.{u}) in
attribute [local simp] treeClosed in
set_predicate Hit_d / hit_m (D V a u k p) in M using (3 : Nat), treeTest, treeClosed :=
  ⟪force_at_anchor_sat_l(rowₛ[a,u,k],D,V,D,p,D)⟫

section
variable (I₀ : kpair_convention_l.Interpretation M)
set_predicate CompactValue_d / compactValue_m () bound in M using I₀ :=
  ⟪∀ w P D V E, Formula.satisfies_isOmega_iff(w) → Full_d(w,P,D,V) →
    RandomCode.alphabet_sat_l(w,E) →
    ∃ S C k r t l g a,
      Formula.satisfies_isFunctionSpace_iff(S,w,w) ∧
      (∀ K, K ∈ C ↔ CantorMass.closed_sat_l(w,P,K)) ∧
      check_sat_l(P,w,k) ∧ check_sat_l(P,E,r) ∧ check_sat_l(P,S,t) ∧
      check_sat_l(P,C,l) ∧ gname_sat_l(D,P,g) ∧ name_sat_l(D,a) ∧ norm_name_sat_l(D,V,D,a,a) ∧
      force_all_anchor_sat_l[⟨sample.code.erase,sample.code.closed⟩] (rowₛ[a,g,l,t,r,k],D,V,D) ∧
      ∀ K ∈ C, ∀ u, check_sat_l(P,K,u) →
        ∃ U, ropen_sat_l(D,V,D,U) ∧ represents_sat_l(w,P,D,K,U) ∧
          ∀ p ∈ D, p ∈ U ↔ hit_sat_l(D,V,a,u,k,p)⟫
end

theoremₛ compact_value_in_model (enum : Nat → M.Domain) (onto : Function.Surjective enum) :
    CompactValue_d pairs := by
  intro w P D V E hw random alpha
  obtain_dep ⟨S,C,k,r,t,l,g,a,space,closed,ck,cr,ct,cl,ng,na,norm,all⟩ :=
    named_point_in_model Z enum onto w P D V E hw random alpha
  refine ⟨S,C,k,r,t,l,g,a,space,closed,ck,cr,ct,cl,ng,na,norm,all,?_⟩
  intro K hk u cu
  have hK := (closed K).mp hk
  obtainₛ U,cut := ⟪p ∈ D | CantorMass.almost_sat_l(w,P,p,K)⟫ using pairs
  refine ⟨U,represents_open Z hw random (measurable_closed Z hw random hK) cut,cut,?_⟩
  intro p hp
  have O := random.2.2.1
  have top := random.2.1.2.1
  have nz : p ≠ D := fun eq => KP.mem_irrefl_d kp D (eq ▸ hp)
  let ρ : Env M 3 := ⟨Surface.sp_cons a (Surface.sp_cons u (Surface.sp_cons k Fin.elim0)),
    fun _ => D⟩
  let σ : Env M 6 := ⟨Surface.sp_cons a (Surface.sp_cons g (Surface.sp_cons l
    (Surface.sp_cons t (Surface.sp_cons r (Surface.sp_cons k Fin.elim0))))), fun _ => D⟩
  have test (Ω) (gen : Generic_d M D V D Ω) (gp : Ω p)
      (η : Env (extension_l M zf D V D Ω) 3)
      (val : ∀ i, Qval_d M D V D Ω (ρ.bound i) (η.bound i)) :
      Formula.satisfies η treeTest ↔ Ω K := by
    have gb := gen.upward p P gp top (random.2.2.2.2 p hp)
    have ez := preserves_zfc_l O Z gen
    obtain_dep ⟨e,chk,full,inj⟩ := check_map_l O zf gen gb
    let N := extension_l M zf D V D Ω
    let pair := kpair_interpretation_l N ez.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l ez)))
    obtain_dep ⟨G,vg⟩ := name_value_l (R := V) (z := D) (U := Ω) ng.1
    let ξ : Env N 6 := ⟨Surface.sp_cons (η.bound 0) (Surface.sp_cons G (Surface.sp_cons (e C)
      (Surface.sp_cons (e S) (Surface.sp_cons (e E) (Surface.sp_cons (e w) Fin.elim0))))),
      fun _ => G⟩
    have vals : ∀ i, Qval_d M D V D Ω (σ.bound i) (ξ.bound i) :=
      Fin.cases (val 0) (Fin.cases vg (Fin.cases (chk C l cl) (Fin.cases (chk S t ct)
        (Fin.cases (chk E r cr) (Fin.cases (chk w k ck) (fun i => Fin.elim0 i))))))
    have sat := (forcing_closed_truth_l zf O gen sample.code.erase sample.code.closed σ ξ
      vals).mp ⟨p,gp,all p hp nz⟩
    have read : Sample_d pair (e w) (e E) (e S) (e C) G (η.bound 0) :=
      (sample_sat_l pair ez.1 ξ (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1)
        .newest).mp sat
    have ew : η.bound 2 = e w := qval_unique_l (val 2) (chk w k ck)
    have ek : η.bound 1 = e K := qval_unique_l (val 1) (chk K u cu)
    apply (inTree_sat_l N η (.bound 2) (.bound 1) .newest).trans
    change InTree_d N (η.bound 2) (η.bound 1) (η.bound 0) ↔ Ω K
    rw [ew,ek,read.2.2.2 (e K) ((full C _).mpr ⟨K,hk,rfl⟩)]
    exact (gname_value_l zf O gen ng vg e chk (e K)).trans
      ⟨fun ⟨_,h,j⟩ => inj j ▸ h,fun h => ⟨K,h,rfl⟩⟩
  rw [cut, and_iff_right hp,all_filters Z hw random enum onto hK hp]
  change _ ↔ Forces_d M D V D treeTest ρ p
  have name {v s} (c : Check_d M P v s) := check_name_l M (check_range_l M zf) top c
  constructor
  · intro h
    apply forces_countable_l O zf enum onto treeTest treeClosed ρ
      (Fin.cases na (Fin.cases (name cu) (Fin.cases (name ck) (fun i => Fin.elim0 i)))) hp nz
    exact fun Ω gen gp η val => (test Ω gen gp η val).mpr (h Ω gen gp)
  intro force Ω gen gp
  obtain_dep ⟨x,vx⟩ := name_value_l (R := V) (z := D) (U := Ω) na
  obtain_dep ⟨y,vy⟩ := name_value_l (R := V) (z := D) (U := Ω) (name cu)
  obtain_dep ⟨z,vz⟩ := name_value_l (R := V) (z := D) (U := Ω) (name ck)
  let η : Env (extension_l M zf D V D Ω) 3 :=
    ⟨Surface.sp_cons x (Surface.sp_cons y (Surface.sp_cons z Fin.elim0)),fun _ => x⟩
  have vals : ∀ i, Qval_d M D V D Ω (ρ.bound i) (η.bound i) :=
    Fin.cases vx (Fin.cases vy (Fin.cases vz (fun i => Fin.elim0 i)))
  exact (test Ω gen gp η vals).mp ((forcing_closed_truth_l zf O gen treeTest treeClosed ρ η
    vals).mp ⟨p,gp,force⟩)

def compactValue : Sentence := ⟨compactValue_m,compactValue_m_freeClosed⟩

theoremₛ derives_compactValue : Derives ZFC compactValue := by
  apply Values.derive_on_countable_grounds
  intro N C enum onto η
  let I₀ := kpair_interpretation_l N C.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l C)))
  exact (compactValue_sat_l I₀ C.1 (ZFC.models_zf_l C) η).mpr (compact_value_in_model C enum onto)

end InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
