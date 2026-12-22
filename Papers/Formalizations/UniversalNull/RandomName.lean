import Formalizations.UniversalNull.ClosedDecision
import CanonicalNames

/-! One normalized name works for every old compact test. The checked
set of points of K is used only to read its tree. In particular the
name is fixed before choosing a positive compact condition. -/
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
section
variable (I₀ : kpair_convention_l.Interpretation M)
set_predicate Sample_d / sample_m (w E S C G x) in M using I₀ :=
  ⟪x ⊆ w ∧ (∀ f ∈ S, ∀ J, ¬ RandomCode.recurs_sat_l(w,E,J,f,x)) ∧
    (∀ Y ∈ G, inTree_sat_l(w,Y,x)) ∧
    ∀ K ∈ C, inTree_sat_l(w,K,x) ↔ K ∈ G⟫
end

def sample : UnarySchema 5 := {
  code := closedₛ sample_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }

theoremₛ sample_extension (hw : M.IsOmega w) (random : Full_d pairs w P D V)
    (alpha : RandomCode.Alphabet_d pairs w E)
    (space : M.IsFunctionSpace pairs S w w)
    (closed : ∀ K, M.mem K C ↔ Closed_d M w P K)
    {N : Structure.{u}} (L₀ : N.Models ZFC)
    (e : M.Domain → N.Domain) (inj : Function.Injective e)
    (full : ∀ a y, N.mem y (e a) ↔ ∃ t, M.mem t a ∧ e t = y)
    {Ω : N.Domain} (sub : N.MemberSubset Ω (e D))
    (gen : Generic_d M D V D (fun p => N.mem (e p) Ω)) :
    ∃ x, Sample_d (kpair_interpretation_l N L₀.1 (KP.exists_pair
      (ZF.modelsKP (ZFC.models_zf_l L₀)))) (e w) (e E) (e S) (e C) Ω x := by
  obtain_dep ⟨x,xw,read,esc⟩ := read_full Z hw random L₀ e inj full alpha sub gen
  have mem {a b} : N.mem (e a) (e b) ↔ M.mem a b := image_member_l e inj full
  have tree : ∀ Y, N.mem Y Ω → InTree_d N (e w) Y x := by
    intro Y hy n hn
    obtain ⟨A,_,rfl⟩ := (full D Y).mp (sub Y hy)
    obtain ⟨m,hm,rfl⟩ := (full w n).mp hn
    obtain_dep ⟨y,yy,agree⟩ := read A hy m hm
    exact ⟨e y,mem.mpr yy,agree⟩
  refine ⟨x,xw,?_,tree,?_⟩
  · intro f hf
    obtain ⟨g,hg,rfl⟩ := (full S f).mp hf
    exact esc g ((space g).mp hg)
  intro K hk
  obtain ⟨B,hb,rfl⟩ := (full C K).mp hk
  refine ⟨fun hit => ?_,tree _⟩
  rcases generic_closed Z hw random gen ((closed B).mp hb) with yes | no
  · exact yes
  obtain_dep ⟨Y,gy,n,hn,apart⟩ := no
  obtain_dep ⟨k,hk,ak⟩ := hit (e n) (mem.mpr hn)
  obtain ⟨a,ab,rfl⟩ := (full B k).mp hk
  obtain_dep ⟨y,yy,ay⟩ := read Y gy n hn
  exfalso
  apply apart y yy a ab
  intro i hi
  exact mem.symm.trans (((link (flip ay) ak) (e i) (mem.mpr hi)).trans mem)

section
variable (I₀ : kpair_convention_l.Interpretation M)
set_predicate NamedPoint_d / namedPoint_m () bound in M using I₀ :=
  ⟪∀ w P D V E, Formula.satisfies_isOmega_iff(w) → Full_d(w,P,D,V) →
    RandomCode.alphabet_sat_l(w,E) →
    ∃ S C k r t l g a,
      Formula.satisfies_isFunctionSpace_iff(S,w,w) ∧
      (∀ K, K ∈ C ↔ CantorMass.closed_sat_l(w,P,K)) ∧
      check_sat_l(P,w,k) ∧ check_sat_l(P,E,r) ∧ check_sat_l(P,S,t) ∧
      check_sat_l(P,C,l) ∧ gname_sat_l(D,P,g) ∧ name_sat_l(D,a) ∧ norm_name_sat_l(D,V,D,a,a) ∧
      force_all_anchor_sat_l[⟨sample.code.erase,sample.code.closed⟩] (rowₛ[a,g,l,t,r,k],D,V,D)⟫
end

theoremₛ named_point_in_model (enum : Nat → M.Domain) (onto : Function.Surjective enum) :
    NamedPoint_d pairs := by
  intro w P D V E hw random alpha
  have top := random.2.1.2.1
  have O := random.2.2.1
  obtainₛ S,space := ⟪w ⟶ w⟫ using pairs
  obtainₛ Q,pow := ⟪𝒫(P)⟫
  obtainₛ C,cut := ⟪K ∈ Q | CantorMass.closed_sat_l(w,P,K)⟫
  have closed K : M.mem K C ↔ Closed_d M w P K :=
    (cut K).trans ⟨And.right,fun h => ⟨(pow K).mpr h.1,h⟩⟩
  obtain_dep ⟨k,ck,nk,_⟩ := zf_check_l M zf top w
  obtain_dep ⟨r,cr,nr,_⟩ := zf_check_l M zf top E
  obtain_dep ⟨t,ct,nt,_⟩ := zf_check_l M zf top S
  obtain_dep ⟨l,cl,nl,_⟩ := zf_check_l M zf top C
  obtain_dep ⟨g,ng⟩ := gname_exists_l zf top
  let ρ : Env M 5 := ⟨Surface.sp_cons g (Surface.sp_cons l (Surface.sp_cons t
    (Surface.sp_cons r (Surface.sp_cons k Fin.elim0)))), fun _ => D⟩
  have names : ∀ i, Name_d M D (ρ.bound i) := Fin.cases ng.1
    (Fin.cases nl (Fin.cases nt (Fin.cases nr (Fin.cases nk (fun i => Fin.elim0 i)))))
  obtain_dep ⟨a,na,norm,pick⟩ := maximum_l O Z sample ρ names
  refine ⟨S,C,k,r,t,l,g,a,space,closed,ck,cr,ct,cl,ng,na,norm,?_⟩
  intro p hp ne
  have env : (⟨Surface.sp_cons a ρ.bound,fun _ => D⟩ : Env M 6) = ρ.push a := by
    rw [Env.mk.injEq]
    exact ⟨funext (Fin.cases rfl (fun _ => rfl)),rfl⟩
  rw [env]
  apply (pick p hp ne).mp
  apply forces_countable_l O zf enum onto (.existsE sample.code.erase)
    sample.code.closed ρ names hp ne
  intro Ω gen gp ξ val
  have gb := gen.upward p P gp top (random.2.2.2.2 p hp)
  have ez := preserves_zfc_l O Z gen
  obtain_dep ⟨e,chk,full,inj⟩ := check_map_l O zf gen gb
  let N := extension_l M zf D V D Ω
  let pair := kpair_interpretation_l N ez.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l ez)))
  have read := gname_value_l zf O gen ng (val 0) e chk
  have sub : N.MemberSubset (ξ.bound 0) (e D) := by
    intro x hx
    obtain_dep ⟨q,gq,rfl⟩ := (read x).mp hx
    exact (full D _).mpr ⟨q,(gen.proper q gq).1,rfl⟩
  have eq : (fun p => N.mem (e p) (ξ.bound 0)) = Ω := by
    funext p
    apply propext
    exact (read (e p)).trans ⟨fun ⟨_,h,j⟩ => inj j ▸ h,fun h => ⟨p,h,rfl⟩⟩
  obtain_dep ⟨x,result⟩ := sample_extension Z hw random alpha space closed ez e inj full sub
    (eq.symm ▸ gen)
  apply (Formula.satisfies_exists_iff _ _).mpr
  refine ⟨x,(UnarySchema.denote_iff sample ξ x).mp ?_⟩
  apply (sample_sat_l pair ez.1 (ξ.push x) (.bound 5) (.bound 4) (.bound 3)
    (.bound 2) (.bound 1) .newest).mpr
  change Sample_d _ (ξ.bound 4) (ξ.bound 3) (ξ.bound 2) (ξ.bound 1) (ξ.bound 0) x
  have ew : ξ.bound 4 = e w := qval_unique_l (val 4) (chk w k ck)
  have ee : ξ.bound 3 = e E := qval_unique_l (val 3) (chk E r cr)
  have es : ξ.bound 2 = e S := qval_unique_l (val 2) (chk S t ct)
  have ec : ξ.bound 1 = e C := qval_unique_l (val 1) (chk C l cl)
  rw [ew,ee,es,ec]
  exact result

def namedPoint : Sentence := ⟨namedPoint_m,namedPoint_m_freeClosed⟩

theoremₛ derives_namedPoint : Derives ZFC namedPoint := by
  apply Values.derive_on_countable_grounds
  intro N C enum onto η
  let I₀ := kpair_interpretation_l N C.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l C)))
  exact (namedPoint_sat_l I₀ C.1 η).mpr (named_point_in_model C enum onto)

end InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
