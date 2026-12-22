import Formalizations.UniversalNull.RelativeWord

/-! A dyadic density lemma for arbitrary internally measurable sets.
Deleting a prefix gives the normalized distribution on its cylinder.
The precision and the requested minimum depth may both be nonstandard. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "fn" => M.IsSetFunctionFromTo pairs
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}
variable {I U J F G H K A S z B E Y W L Q : M.Domain}
variable {N O C e o u v : M.Domain}
local_alias "plus" => M.IsOrdinalAddition pairs
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
variable {α β γ δ : M.Domain}
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
section
variable (I₀ : kpair_convention_l.Interpretation M)
set_predicate Thick_d / thick_m (w P A n a r) in M using I₀ :=
  ⟪∃ U, CantorMass.error_sat_l(w,P,r,U) ∧ ∀ x ∈ P, x ∉ U →
    ∀ y ∈ P, attach_sat_l(w,n,a,x,y) → y ∈ A⟫

set_predicate RelativeDensity_d / relativeDensity_m () bound in M using I₀ :=
  ⟪∀ w P A, Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isPowerSet_iff(P,w) →
    CantorMass.meas_sat_l(w,P,A) → ¬ CantorMass.null_sat_l(w,P,A) →
    ∀ r ∈ w, ∀ d ∈ w, ∃ n ∈ w, d ⊆ n ∧ ∃ a ∈ P, a ⊆ n ∧ Thick_d(w,P,A,n,a,r)⟫
end

theoremₛ relative_density (hw : M.IsOmega w) (py : pow P w)
    (meas : Meas_d pairs w P A) (pos : ¬ Null_d pairs w P A)
    (hr : M.mem r w) (hd : M.mem d w) :
    ∃ n, M.mem n w ∧ M.MemberSubset d n ∧ ∃ a, M.mem a P ∧ M.MemberSubset a n ∧
      Thick_d pairs w P A n a r := by
  have wo := hw.isOrdinal kp
  have miss : ∃ i, M.mem i w ∧ ¬ ∃ T, Error_d pairs w P i T ∧ M.MemberSubset A T := by
    apply Classical.byContradiction
    intro no
    refine pos ⟨meas.1,?_⟩
    intro i hi
    apply Classical.byContradiction
    exact fun fail => no ⟨i,hi,fun ⟨T,h,sub⟩ => fail ⟨T,h.1,h.2,sub⟩⟩
  obtain_dep ⟨i,hi,miss⟩ := miss
  obtain_dep ⟨k,s,hk⟩ := hw.1.2 i hi
  obtain_dep ⟨l,kr,_⟩ := ZF.ordinalAddition_existsUnique zf pairs k (wo.mem hr)
  have hl := ZF.ordinalAddition_mem_omega zf pairs hw hk hr kr
  obtain_dep ⟨U,C,err,cl,out⟩ := meas.2 l hl
  have big : ¬ Tiny_d pairs w k C := by
    intro tiny
    have kl : M.MemberSubset k l := fun _ h =>
      ZF.ordinalAddition_left_member_mem_value zf pairs (wo.mem hk) (wo.mem hr) h kr
    have ec : Error_d pairs w P k C := ⟨open_of_clopen cl,light Z P tiny⟩
    obtain_dep ⟨T,et,un⟩ := error_add Z hw py hk s.predecessor_mem (error_weaken Z err kl) ec
    refine miss ⟨T,et,?_⟩
    intro x hx
    by_cases v : M.mem x U
    · exact (un x).mpr (.inl v)
    exact (un x).mpr (.inr ((out x v).mp hx))
  obtain_dep ⟨j,hj,dc⟩ := cl.2
  obtain_dep ⟨n,hn,dn,jn⟩ := join_nat Z hw hd hj
  obtain_dep ⟨m,nr,_⟩ := ZF.ordinalAddition_existsUnique zf pairs n (wo.mem hr)
  have dec := later dc jn
  obtain_dep ⟨a,ac,an,small⟩ := good_word Z hw py hn hk hr nr kr err.2 dec big
  obtain_dep ⟨V,pull⟩ := pull_exists Z w P n a U
  have thin : Light_d pairs w P r V := by
    intro X cx xv
    obtain_dep ⟨Y,slice⟩ := slice_exists Z w P n a X
    apply (tiny_slice Z hw py hn hr nr cx.1 slice).mpr
    apply Classical.byContradiction
    intro no
    refine small Y ⟨push_clopen Z hw py hn slice cx,?_,?_,no⟩
    · intro y hy
      obtain_dep ⟨yp,x,hx,xy⟩ := (slice y).mp hy
      obtain_dep ⟨_,v,hv,xv⟩ := (pull x).mp (xv x hx)
      exact unique Z hw py hn (err.1.1 v hv) yp xv xy ▸ hv
    intro y hy
    obtain_dep ⟨_,_,_,xy⟩ := (slice y).mp hy
    exact xy.1
  refine ⟨n,hn,dn,a,cl.1 a ac,an,V,⟨pull_open Z hw py hn pull err.1,thin⟩,?_⟩
  intro x hx no y hy xy
  exact (out y (fun u => no ((pull x).mpr ⟨hx,y,u,xy⟩))).mpr (dec a ac y hy xy.1)

def relativeDensity : Sentence := ⟨relativeDensity_m,relativeDensity_m_freeClosed⟩

theoremₛ derives_relativeDensity : Derives ZFC relativeDensity := by
  apply Values.derive_on_countable_grounds
  intro N z _ _ η
  apply (relativeDensity_sat_l (pairing z) z.1 η).mpr
  exact fun _ _ _ hw py meas pos _ hr _ hd => relative_density z hw py meas pos hr hd

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
