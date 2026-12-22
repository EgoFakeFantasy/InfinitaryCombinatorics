import Formalizations.UniversalNull.LaneBound

/-! A unary key retains its independent tail. Moving the key and leaving
that tail intact gives a bijection even on the unused random bits. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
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

variable {A B C E F G H I J K L S U W Y v u z : M.Domain}
local_alias "plus" => M.IsOrdinalAddition pairs
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs

open InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
variable {N O e o : M.Domain}


open InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput

variable (K₀ : kpair_convention_l.Interpretation M) in
set_predicate Unary_d / unary_m (w k t a) in M using K₀ :=
  ⟪∃ n ∈ w, Formula.satisfies_isSuccessor_iff(n,k) ∧ attach_sat_l(w,n,k,t,a)⟫

variable (K₀ : kpair_convention_l.Interpretation M) in
set_predicate Stream_d / stream_m (w P N f a x b y) in M using K₀ :=
  ⟪(N ⊆ a ∧ Formula.satisfies_extensionalEq_iff_eq(a,b) ∧ Formula.satisfies_extensionalEq_iff_eq(x,y)) ∨
    (∃ k ∈ N, ∃ l ∈ N, ∃ t ∈ P, unary_sat_l(w,k,t,a) ∧ unary_sat_l(w,l,t,b) ∧
      point_sat_l(f,k,x,l,y))⟫

theoremₛ unary_read (code : Unary_d pairs w k t a) :
    M.MemberSubset k a ∧ ¬ M.mem k a := by
  obtain_dep ⟨n,_,s,p⟩ := code
  exact ⟨fun i h => (p.1 i ((s i).mpr (.inl h))).mp h,
    fun h => KP.mem_irrefl_d kp k ((p.1 k s.predecessor_mem).mpr h)⟩

theoremₛ unary_make (hw : M.IsOmega w) (py : pow P w) (hk : M.mem k w) (t : M.Domain) :
    ∃ a, M.mem a P ∧ Unary_d pairs w k t a := by
  obtain_dep ⟨n,s,hn⟩ := hw.1.2 k hk
  obtain_dep ⟨a,ha,p⟩ := attach Z hw py hn k t
  exact ⟨a,ha,n,hn,s,p⟩

theoremₛ unary_find (hw : M.IsOmega w) (py : pow P w) (hN : M.mem N w)
    (small : ¬ M.MemberSubset N a) : ∃ k, M.mem k N ∧ ∃ t, M.mem t P ∧ Unary_d pairs w k t a := by
  obtainₛ D,cut := ⟪k ∈ N | k ∉ a⟫
  have pos : ∃ k, M.mem k D := by
    apply Classical.byContradiction
    exact fun no => small fun k hk => Classical.byContradiction fun ka =>
      no ⟨k,(cut k).mpr ⟨hk,ka⟩⟩
  obtain_dep ⟨k,hd,least⟩ := KP.mem_minimal_exists_d kp pos
  obtain ⟨kn,ka⟩ := (cut k).mp hd
  have wo := hw.isOrdinal kp
  obtain_dep ⟨n,s,hn⟩ := hw.1.2 k (wo.transitive N hN k kn)
  have ag : CantorMass.Agree_d M n k a := by
    intro i hi
    rcases (s i).mp hi with ik | eq
    · have ia : M.mem i a := Classical.byContradiction fun no =>
        least i ((cut i).mpr ⟨(wo.mem hN).transitive k kn i ik,no⟩) ik
      exact ⟨fun _ => ia,fun _ => ik⟩
    have e : i = k := Z.1.eq_of_same_members i k eq
    subst i
    exact ⟨fun h => (KP.mem_irrefl_d kp k h).elim,fun h => (ka h).elim⟩
  obtain_dep ⟨t,ht,p⟩ := strip Z hw py ag
  exact ⟨k,kn,t,ht,n,hn,s,p⟩

theoremₛ unary_decode (hw : M.IsOmega w) (py : pow P w) (hk : M.mem k w) (hl : M.mem l w)
    (ht : M.mem t P) (hu : M.mem u P) (a₁ : Unary_d pairs w k t a) (a₂ : Unary_d pairs w l u a) :
    k = l ∧ t = u := by
  have eq : k = l := by
    rcases (hw.isOrdinal kp).compare_eq_l Z.1 hk hl with eq | lt | gt
    · exact eq
    · exact ((unary_read Z a₁).2 ((unary_read Z a₂).1 k lt)).elim
    exact ((unary_read Z a₂).2 ((unary_read Z a₁).1 l gt)).elim
  subst l
  obtain_dep ⟨i,_,si,ti⟩ := a₁
  obtain_dep ⟨j,_,sj,uj⟩ := a₂
  have e := Z.1.eq_of_same_members i j (fun x => (si x).trans (sj x).symm)
  subst j
  exact ⟨rfl,injective Z hw py ht hu ti uj⟩

theoremₛ unary_unique (hw : M.IsOmega w) (py : pow P w)
    (ha : M.mem a P) (hb : M.mem b P) (ua : Unary_d pairs w k t a) (ub : Unary_d pairs w k t b) : a = b := by
  obtain_dep ⟨i,hi,si,ti⟩ := ua
  obtain_dep ⟨j,_,sj,tj⟩ := ub
  have e := Z.1.eq_of_same_members i j (fun x => (si x).trans (sj x).symm)
  subst j
  exact unique Z hw py hi ha hb ti tj

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
