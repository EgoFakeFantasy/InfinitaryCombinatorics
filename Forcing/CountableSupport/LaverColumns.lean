import LaverPaving

/-! Possible digits above Laver stems, including uniform finite stabilization. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Laver
open YesMetaZFC.SetTheory.Descriptive Miller
variable {ω S A T B R p q r t s v u x D : M.Domain}
local_alias "order" => TreeFactor.TreeOrder_d (M := M) test ω A T S
local_alias "aux" => Miller.Poset_d pairs ω B R S
variable {X Y F J Q K L C W H E c a b i j k n l d f g h z y o P w : M.Domain}

variable {N U G : M.Domain}

section
variable (M : Structure.{u})

set_predicate Marks_d / marks_m (A H n q) in M :=
  ⟪∃ d ∈ A, q ⊆ d ∧ entry_sat_l(n,d,H)⟫

set_predicate Assures_d / assures_m (A H n q) in M :=
  ⟪∀ r ∈ A, r ⊆ q → ∃ y ∈ A, y ⊆ r ∧ marks_sat_l(A,H,n,y)⟫

set_predicate Ends_d / ends_m (ω A H k q) in M :=
  ⟪∀ n ∈ ω, k ∈ n → ∀ r ∈ A, r ⊆ q → ¬ marks_sat_l(A,H,n,r)⟫
end

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Trail_d / trail_m (ω A H p t n) in M using I :=
  ⟪∃ q ∈ A, q ⊆ p ∧ trunk_sat_l(ω,q,t) ∧ assures_sat_l(A,H,n,q)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Further_d / further_m (ω A H p t i n) in M using I :=
  ⟪∃ a ∈ ω, i ∈ a ∧ ∃ v ∈ p, fseq_end_sat_l(ω,v,t,a) ∧ trail_sat_l(ω,A,H,p,v,n)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Options_d / options_m (ω A H p t i Y) in M using I :=
  ⟪∀ n, n ∈ Y ↔ n ∈ ω ∧ further_sat_l(ω,A,H,p,t,i,n)⟫

theoremₛ options (ω A H p t i : M.Domain) : ∃ Y, Options_d pairs ω A H p t i Y := by
  obtainₛ Y,law := ⟪n ∈ ω | further_sat_l(ω,A,H,p,t,i,n)⟫ using pairs
  exact ⟨Y,law⟩

/-- One fixed digit available above arbitrarily large immediate
children can be made predense without extending the stem. -/
theoremₛ trail_join (hw : M.IsOmega ω) (pos : order) (m : aux)
    (hp : M.mem p A) (ht : M.mem t p)
    (many : ∀ i, M.mem i ω → Further_d pairs ω A H p t i n) :
    Trail_d pairs ω A H p t n := by
  obtainₛ D,law := ⟪q ∈ A | assures_sat_l(A,H,n,q)⟫
  obtain_dep ⟨Q,hQ,sub,trunk,hit⟩ := weave Z hw pos m hp ht (D := D) (by
    intro i hi
    obtain_dep ⟨a,ha,na,u,hu,ext,q,hq,qp,stem,bar⟩ := many i hi
    exact ⟨a,ha,na,u,hu,ext,q,hq,qp,stem,(law q).mpr ⟨hq,bar⟩⟩)
  refine ⟨Q,hQ,sub,trunk,?_⟩
  intro r hr rq
  obtain_dep ⟨v,hv,q,hq,_,inc⟩ := hit r rq (tall Z hw m (forget Z hw pos m hr))
  obtain ⟨qa,assure⟩ := (law q).mp hq
  obtain_dep ⟨z,hz,zr,zq⟩ := cone_below Z hw pos m hr qa hv
    (fun y hy vy => inc y (rq y hy) vy)
  obtain_dep ⟨y,hy,yz,mark⟩ := assure z hz zq
  exact ⟨y,hy,go yz zr,mark⟩

theoremₛ trail_child (hw : M.IsOmega ω) (pos : order) (m : aux)
    (hit : Trail_d pairs ω A H p t n) (hi : M.mem i ω) :
    Further_d pairs ω A H p t i n := by
  obtain_dep ⟨q,hq,qp,stem,dense⟩ := hit
  obtain_dep ⟨a,ha,ia,u,hu,ext⟩ := stem.2.2 t stem.1 (fun _ h => h) i hi
  obtain_dep ⟨r,hr,tr,cut⟩ := restrict Z hw pos m hq hu
    (stem.2.2 u hu (Fseq_end_d.subset_l pairs ext))
  have rq : M.MemberSubset r q := fun x hx => ((cut x).mp hx).1
  exact ⟨a,ha,ia,u,qp u hu,ext,r,hr,go rq qp,tr,fun s hs sr => dense s hs (go sr rq)⟩

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Stable_d / stable_m (ω A H p t j) in M using I :=
  ⟪∃ i ∈ ω, ∀ n ∈ j, further_sat_l(ω,A,H,p,t,i,n) → trail_sat_l(ω,A,H,p,t,n)⟫

/-- A finite initial segment of the possible digits stabilizes
uniformly. The induction on the length takes place inside M. -/
theoremₛ stabilize (hw : M.IsOmega ω) (pos : order) (m : aux)
    (hp : M.mem p A) (ht : M.mem t p) (H : M.Domain) :
    ∀ j, M.mem j ω → Stable_d pairs ω A H p t j := by
  apply hw.induction (Stable_d pairs ω A H p t)
  · obtainₛ Y,law := ⟪j ∈ ω | stable_sat_l(ω,A,H,p,t,j)⟫ using pairs
    exact ⟨Y,law⟩
  · intro z hz
    obtain_dep ⟨e,_,he⟩ := hw.1.1
    exact ⟨e,he,fun n hn => (hz n hn).elim⟩
  rintro j hj ⟨i,hi,stable⟩ u succ
  obtain_dep ⟨k,hk,now⟩ : ∃ k, M.mem k ω ∧
      (Further_d pairs ω A H p t k j → Trail_d pairs ω A H p t j) := by
    by_cases ok : Trail_d pairs ω A H p t j
    · exact ⟨i,hi,fun _ => ok⟩
    obtain_dep ⟨k,no⟩ := Classical.not_forall.mp
      (fun many => ok (trail_join Z hw pos m hp ht many))
    obtain_dep ⟨hk,no⟩ := Classical.not_imp.mp no
    exact ⟨k,hk,fun h => (no h).elim⟩
  obtain_dep ⟨b,hb,ib,kb⟩ := above_two Z hw hi hk
  refine ⟨b,hb,?_⟩
  rintro n hn ⟨a,ha,ba,v⟩
  have lt := ((hw.isOrdinal kp).mem ha).transitive b ba
  rcases (succ n).mp hn with nj | eq
  · exact stable n nj ⟨a,ha,lt i ib,v⟩
  have same := Z.1.eq_of_same_members n j eq
  subst n
  exact now ⟨a,ha,lt k kb,v⟩

end Laver
end InfinitaryCombinatorics.CountableSupport
