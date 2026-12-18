import TowerFusion

/-! Strictly increasing markers on a single sequence of finite orders.
Only eventual membership in the order is required at each marker. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Characteristics.Towers
open YesMetaZFC.SetTheory.Combinatorics YesMetaZFC.SetTheory.FilterZF
open YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N μ θ κ o η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs
local_alias "ord" => M.IsOrdinal
local_alias "inf" => Sp_inf_d pairs w
local_alias "fe" => Fe_subset_d pairs w
local_alias "seq" => fun F i => M.IsSetFunction pairs F ∧ M.IsDomainOf pairs i F
local_alias "along" => Along pairs w

section
variable (M : Structure.{u})

set_predicate Smaller_d / smaller_m (w f g) in M :=
  ⟪∃ k ∈ w, ∀ n ∈ w, n ∉ k → ∀ x y, entry_sat_l(n,x,f) → entry_sat_l(n,y,g) → x ∈ y⟫

private set_predicate Exceed_d / exceed_m (g n y) in M :=
  ⟪∀ x, entry_sat_l(n,x,g) → x ∈ y⟫
end

variable (I : kpair_convention_l.Interpretation M) in
private set_predicate Raise_d / raise_m (w F g) in M using I :=
  ⟪∃ i, Formula.satisfies_isDomain_iff(i,F) ∧ Formula.satisfies_isFunctionFromTo_iff(g,w,w) ∧
    ∀ j f, entry_sat_l(j,f,F) → smaller_sat_l(w,f,g)⟫

/-- Use the existing witness converting 𝔟 into a family of dense opens.
A point in their intersection would bound the unbounded family. -/
theoremₛ strict_bound (hw : M.IsOmega w) (po : ord p) (closed : Closed pairs w p)
    (size : card α p) (sq : seq F α) (reals : ∀ i f, ent i f F → func f w w) :
    ∃ g, func g w w ∧ ∀ i f, ent i f F → Smaller_d M w f g := by
  obtainₛ P,power := ⟪𝒫(w)⟫
  obtainₛ N,space := ⟪w ⟶ w⟫ using pairs
  obtain_dep ⟨b,bc,bn⟩ := ev_b_exists_l pairs Z hw space
  have lt : M.mem p b := by
    suffices no : ¬ M.MemberSubset b p by
      rcases KP.ordinal_trichotomy_l kp po bc.1 with eq | small | big
      · exact (no (eq ▸ fun _ => id)).elim
      · exact small
      exact (no (po.transitive.memberSubset big)).elim
    intro sub
    obtain_dep ⟨G,cap,dense,empty⟩ := dense_from_unbounded Z hw power space
      ((b_number Z hw space b).mpr ⟨bc,bn⟩)
    obtain_dep ⟨X,hx,_,all⟩ := distribute Z hw po closed (omega_live Z hw)
      (trans_card Z cap (ZF.exists_inclusionInjection zf pairs sub)) dense
    exact empty ⟨X,hx,all⟩
  obtain_dep ⟨U,ran⟩ := ZF.exists_range_of_setFunction zf pairs sq.1 sq.2
  have sub : M.MemberSubset U N := by
    intro f hf
    obtain_dep ⟨i,e⟩ := (ran f).mp hf
    exact (space f).mpr (reals i f e)
  obtain_dep ⟨g,hg,all⟩ := ev_small_bound_l pairs bn lt sub (small_range Z po size sq.1 sq.2 ran)
  have fg := (space g).mp hg
  let ρ := (Definable.nilEnv w).push g
  let φ : BinarySchema 1 := {
    code := closedₛ exceed_m (.bound 2) (.bound 1) .newest }
  have rel n y : φ.denote ρ n y ↔ Exceed_d M g n y :=
    readₛ exceed_sat_l M Z.1 ((ρ.push n).push y)
      (.bound 2) (.bound 1) .newest
  obtain_dep ⟨h,fh,high⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := w) (Y := w) (by
    intro n hn
    obtain_dep ⟨x,hx,nx⟩ := fg.2.2 n hn
    obtain_dep ⟨y,sy,hy⟩ := hw.1.2 x hx
    exact ⟨y,hy,(rel n y).mpr (fun a na => (fg.1.2 n x a nx na) ▸ sy.predecessor_mem)⟩)
  refine ⟨h,fh,?_⟩
  intro i f e
  obtain_dep ⟨k,hk,tail⟩ := all f ((ran f).mpr ⟨i,e⟩)
  refine ⟨k,hk,?_⟩
  intro n hn ne x y nx ny
  obtain_dep ⟨z,hz,nz⟩ := fg.2.2 n hn
  have zy := (rel n y).mp (high n y ny) z nz
  rcases tail n hn ne x z nx nz with xz | eq
  · exact ((hw.isOrdinal kp).mem (fh.output_mem_of_pairMember ny)).transitive z zy x xz
  exact eq.symm ▸ zy

structure Markers (I : kpair_convention_l.Interpretation M) (w p A H : M.Domain) : Prop where
  seqA : M.IsSetFunction I A ∧ M.IsDomainOf I p A
  rows : ∀ i f, Entry_d M i f A → M.IsSetFunctionFromTo I f w w
  width : M.IsSetFunctionFromTo I H w w
  inc : ∀ i j f g, M.mem i j → Entry_d M i f A → Entry_d M j g A → Smaller_d M w f g
  cap : ∀ i f, Entry_d M i f A → Smaller_d M w f H

theoremₛ markers (hw : M.IsOmega w) (po : ord p) (closed : Closed pairs w p) :
    ∃ A H, Markers pairs w p A H := by
  let ρ := (Definable.nilEnv w).push w
  let φ : BinarySchema 1 := {
    code := closedₛ raise_m (.bound 2) (.bound 1) .newest }
  have rel F g : φ.denote ρ F g ↔ Raise_d pairs w F g :=
    readₛ raise_sat_l pairs Z.1 ((ρ.push F).push g)
      (.bound 2) (.bound 1) .newest
  obtain_dep ⟨A,sq,rows,inc⟩ := build Z hw po (fun _ f => func f w w)
    (fun _ _ f g => Smaller_d M w f g) φ ρ rel (fun i F hi sf reals _ =>
      strict_bound Z hw po closed (ZF.exists_inclusionInjection zf pairs (po.transitive.memberSubset hi))
        sf (fun j f e => reals j f e))
  obtain_dep ⟨H,fh,cap⟩ := strict_bound Z hw po closed (self_card Z p) sq rows
  exact ⟨A,H,sq,rows,fh,inc,cap⟩

theoremₛ Markers.single (a : Markers pairs w p A H)
    (xv : Seen_d M A i n x) (yv : Seen_d M A i n y) : x = y := by
  obtain_dep ⟨f,hf,nx⟩ := xv
  obtain_dep ⟨g,hg,ny⟩ := yv
  have eq := a.seqA.1.2 i f g hf hg
  subst g
  exact (a.rows i f hf).1.2 n x y nx ny

theoremₛ Markers.ordered (a : Markers pairs w p A H) (hi : M.mem i p) (hj : M.mem j p)
    (ij : M.mem i j) :
    along w (fun n => ∃ x y, Seen_d M A i n x ∧ Seen_d M A j n y ∧ M.mem x y) := by
  obtain_dep ⟨f,hf⟩ := (a.seqA.2 i).mp hi
  obtain_dep ⟨g,hg⟩ := (a.seqA.2 j).mp hj
  obtain_dep ⟨k,hk,lt⟩ := a.inc i j f g ij hf hg
  refine ⟨k,⟨k,hk,self_card Z k⟩,?_⟩
  intro n hn ne
  obtain_dep ⟨x,_,nx⟩ := (a.rows i f hf).2.2 n hn
  obtain_dep ⟨y,_,ny⟩ := (a.rows j g hg).2.2 n hn
  exact ⟨x,y,⟨f,hf,nx⟩,⟨g,hg,ny⟩,lt n hn ne x y nx ny⟩

theoremₛ Markers.fits (a : Markers pairs w p A H) (hi : M.mem i p) :
    along w (fun n => ∃ h x, ent n h H ∧ Seen_d M A i n x ∧ M.mem x h) := by
  obtain_dep ⟨f,hf⟩ := (a.seqA.2 i).mp hi
  obtain_dep ⟨k,hk,lt⟩ := a.cap i f hf
  refine ⟨k,⟨k,hk,self_card Z k⟩,?_⟩
  intro n hn ne
  obtain_dep ⟨x,_,nx⟩ := (a.rows i f hf).2.2 n hn
  obtain_dep ⟨h,_,nh⟩ := a.width.2.2 n hn
  exact ⟨h,x,nh,⟨f,hf,nx⟩,lt n hn ne x h nx nh⟩

end Characteristics.Towers
end InfinitaryCombinatorics.CountableSupport
