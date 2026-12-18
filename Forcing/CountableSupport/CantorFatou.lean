import CantorIntersection

/-! The dyadic indicator form of Fatou's lemma, allowing errors tending to zero. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace CantorMass
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M

include Z in
theoremₛ liminf (w P F : M.Domain) : ∃ A, Liminf_d M w P F A := by
  obtainₛ A,cut := ⟪x ∈ P | ∃ n ∈ w, stable_sat_l(w,F,n,x)⟫
  exact ⟨A,cut⟩

variable (J : kpair_convention_l.Interpretation M) in
set_predicate CofinalCost_d / cofinalCost_m (w P F k) in M using J :=
  ⟪∀ n i, n ∈ w → i ∈ w → ∃ j ∈ w, n ∈ j ∧
    ∃ X U V, entry_sat_l(j,X,F) ∧ error_sat_l(w,P,i,U) ∧ error_sat_l(w,P,k,V) ∧
      ∀ x ∈ X, x ∉ U → x ∈ V⟫

/-- The index relation may have gaps and more than one value at a
given index. A good estimate at one value arbitrarily far out suffices
to bound every finite union of cores. -/
theoremₛ core_bound (hw : M.IsOmega w) (cost : CofinalCost_d pairs w P F k) (fl : fin L)
    (cores : ∀ C, M.mem C L → ∃ n, M.mem n w ∧ Core_d M w P F C n)
    (un : M.IsUnionOf Y L) : Bound_d pairs w P k Y := by
  let ρ := (((Definable.nilEnv w).push w).push P).push F
  let φ : BinarySchema 3 := {
    code := closedₛ core_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel C n : φ.denote ρ C n ↔ Core_d M w P F C n :=
    readₛ core_sat_l M Z.1 ((ρ.push C).push n)
      (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨m,hm,cap⟩ := finite_threshold Z hw fl φ ρ (by
    intro C h
    obtain_dep ⟨n,hn,eq⟩ := cores C h
    exact ⟨n,hn,(rel C n).mpr eq⟩)
  intro i hi
  obtain_dep ⟨j,hj,mj,X,U,V,jx,u,v,cover⟩ := cost m i hm hi
  refine ⟨U,V,u,v,?_⟩
  intro x hx no
  obtain_dep ⟨C,hC,e⟩ := (un x).mp hx
  obtain_dep ⟨n,_,nm,c⟩ := cap C hC
  have nj := ((hw.isOrdinal kp).mem hj).transitive m mj n nm
  exact cover x (((((rel C n).mp c) x).mp e).2 j hj nj X jx) no

theoremₛ liminf_union (hw : M.IsOmega w) (lim : Liminf_d M w P F A) :
    ∃ K, card K w ∧ M.IsUnionOf A K ∧
      ∀ C, M.mem C K → ∃ n, M.mem n w ∧ Core_d M w P F C n := by
  obtainₛ Q,pq := ⟪𝒫(P)⟫
  obtainₛ f,fn,read := ⟪n ∈ w ↦ C ∈ Q | core_sat_l(w,P,F,C,n)⟫ using pairs
  case total =>
    intro n _
    obtainₛ C,cut := ⟪x ∈ P | stable_sat_l(w,F,n,x)⟫
    exact ⟨C,cut⟩
  case unique => exact fun _ _ V W v u => Z.1.eq_of_same_members V W fun x => (v x).trans (u x).symm
  case bound => exact fun _ Y _ h => (pq Y).mpr fun x xy => ((h x).mp xy).1
  obtainₛ K,ran := ⟪ranₛ(f)⟫
  have cores C (hc : M.mem C K) : ∃ n, M.mem n w ∧ Core_d M w P F C n := by
    obtain_dep ⟨n,nc⟩ := (ran C).mp hc
    exact ⟨n,(read n C).mp nc⟩
  have un : M.IsUnionOf A K := by
    intro x
    constructor
    · intro hx
      obtain_dep ⟨xp,n,hn,ok⟩ := (lim x).mp hx
      obtain_dep ⟨C,_,nc⟩ := fn.2.2 n hn
      exact ⟨C,(ran C).mpr ⟨n,nc⟩,(((read n C).mp nc).2 x).mpr ⟨xp,ok⟩⟩
    rintro ⟨C,hc,e⟩
    obtain_dep ⟨n,hn,eq⟩ := cores C hc
    obtain ⟨xp,ok⟩ := (eq x).mp e
    exact (lim x).mpr ⟨xp,n,hn,ok⟩
  have small := small_range Z (hw.isOrdinal kp) (refl Z w) fn.1 fn.2.1 ran
  exact ⟨K,small,un,cores⟩

theoremₛ liminf_meas (hw : M.IsOmega w) (py : pow P w)
    (count : card I w) (range : ∀ i X, M.mem i w → ent i X F → M.mem X I)
    (meas : ∀ X, M.mem X I → Meas_d pairs w P X) (lim : Liminf_d M w P F A) :
    Meas_d pairs w P A ∧ ∀ k, CofinalCost_d pairs w P F k → Bound_d pairs w P k A := by
  obtain_dep ⟨K,small,un,cores⟩ := liminf_union Z hw lim
  have good C (hc : M.mem C K) : Meas_d pairs w P C := by
    obtain_dep ⟨_,_,eq⟩ := cores C hc
    exact core_meas Z hw py count range meas eq
  exact ⟨meas_union Z hw py small good un,fun _ cost =>
    bound_union Z hw py small good un fun _ fl sub _ eq =>
      core_bound Z hw cost fl (fun X h => cores X (sub X h)) eq⟩

theoremₛ liminf_lower (hw : M.IsOmega w) (py : pow P w)
    (count : card I w) (range : ∀ i X, M.mem i w → ent i X F → M.mem X I)
    (lim : Liminf_d M w P F A) (sub : M.MemberSubset Y P) (hn : M.mem n w)
    (below : ∀ i X, M.mem i w → M.mem n i → ent i X F → Almost_d pairs w P Y X) :
    Almost_d pairs w P Y A := by
  obtainₛ J,cut := ⟪X ∈ I | ∃ i ∈ w, n ∈ i ∧ entry_sat_l(i,X,F)⟫
  obtainₛ Q,pq := ⟪𝒫(P)⟫
  obtainₛ f,fn,read := ⟪X ∈ J ↦ D ∈ Q | ∀ x, x ∈ D ↔ x ∈ Y ∧ x ∉ X⟫ using pairs
  case total =>
    intro X _
    obtainₛ D,eq := ⟪x ∈ Y | x ∉ X⟫
    exact ⟨D,eq⟩
  case unique =>
    exact fun _ _ D E d e => Z.1.eq_of_same_members D E fun x => (d x).trans (e x).symm
  case bound => exact fun _ D _ h => (pq D).mpr fun x e => sub x ((h x).mp e).1
  obtainₛ L,ran := ⟪ranₛ(f)⟫
  obtainₛ T,diff := ⟪x ∈ Y | x ∉ A⟫
  have size := trans Z (inc Z (fun X h => ((cut X).mp h).1)) count
  apply (almost_null Z sub diff).mpr
  apply countable_union Z hw py (small_range Z (hw.isOrdinal kp) size fn.1 fn.2.1 ran)
  · intro D hd
    obtain_dep ⟨X,xd⟩ := (ran D).mp hd
    obtain ⟨hx,h⟩ := (read X D).mp xd
    obtain_dep ⟨_,i,hi,ni,ix⟩ := (cut X).mp hx
    exact (almost_null Z sub h).mp (below i X hi ni ix)
  intro x h
  obtain ⟨xy,no⟩ := (diff x).mp h
  apply Classical.byContradiction
  intro out
  apply no
  refine (lim x).mpr ⟨sub x xy,n,hn,?_⟩
  intro i hi ni X ix
  obtain_dep ⟨D,_,xd⟩ := fn.2.2 X ((cut X).mpr ⟨range i X hi ix,i,hi,ni,ix⟩)
  exact Classical.byContradiction fun h => out ⟨D,(ran D).mpr ⟨X,xd⟩,
    (((read X D).mp xd).2 x).mpr ⟨xy,h⟩⟩

/-- Increasing the entries modulo null sets increases the liminf.
Only a countable range for the new entries is needed. -/
theoremₛ liminf_mono (hw : M.IsOmega w) (py : pow P w)
    (count : card I w) (range : ∀ i Y, M.mem i w → ent i Y G → M.mem Y I)
    (a : Liminf_d M w P F A) (b : Liminf_d M w P G B)
    (le : ∀ i Y, M.mem i w → ent i Y G → ∃ X, ent i X F ∧ Almost_d pairs w P X Y) :
    Almost_d pairs w P A B := by
  obtain_dep ⟨K,small,un,cores⟩ := liminf_union Z hw a
  have sub C (hc : M.mem C K) : M.MemberSubset C P := by
    obtain_dep ⟨_,_,eq⟩ := cores C hc
    exact fun x e => ((eq x).mp e).1
  apply almost_union Z hw py small sub un
  intro C hc
  obtain_dep ⟨n,hn,eq⟩ := cores C hc
  apply liminf_lower Z hw py count range b (sub C hc) hn
  intro i Y hi ni iy
  obtain_dep ⟨X,ix,h⟩ := le i Y hi iy
  exact almost_trans Z hw py (almost_incl Z hw P (fun x e =>
    ((eq x).mp e).2 i hi ni X ix)) h

variable (J : kpair_convention_l.Interpretation M) in
set_predicate Fatou_d / fatou_m () bound in M using J :=
  ⟪∀ w P I F, Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isPowerSet_iff(P,w) →
    Formula.satisfies_cardinalLessOrEqual_iff(I,w) → (∀ X ∈ I, meas_sat_l(w,P,X)) →
    (∀ i ∈ w, ∀ X, entry_sat_l(i,X,F) → X ∈ I) →
    ∃ A, liminf_sat_l(w,P,F,A) ∧ meas_sat_l(w,P,A) ∧
      (∀ k ∈ w, cofinalCost_sat_l(w,P,F,k) → bound_sat_l(w,P,k,A)) ∧
      ∀ Y, Y ⊆ P → ∀ n ∈ w, (∀ i ∈ w, n ∈ i → ∀ X, entry_sat_l(i,X,F) →
        almost_sat_l(w,P,Y,X)) → almost_sat_l(w,P,Y,A)⟫

noncomputable def fatou : Sentence := ⟨fatou_m,fatou_m_freeClosed⟩

theoremₛ realizes_fatou : Fatou_d pairs := by
  intro w P I F hw py count meas inside'
  have range i X hi := inside' i hi X
  obtain_dep ⟨A,h⟩ := liminf Z w P F
  obtain ⟨good,small⟩ := liminf_meas Z hw py count range meas h
  exact ⟨A,h,good,fun k _ => small k,fun _ sub _ hn low =>
    liminf_lower Z hw py count range h sub hn fun i X hi ni => low i hi ni X⟩

theoremₛ derives_fatou : Derives ZFC fatou := by
  apply FirstOrderSemantics.complete_l Values.extensionality
  intro N z
  rw [Structure.satisfiesSentence_iff]
  let J := kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z)))
  exact fun f => (fatou_sat_l J z.1 (⟨Fin.elim0,f⟩ : Env N 0)).mpr (realizes_fatou z)

end CantorMass
end InfinitaryCombinatorics.CountableSupport
