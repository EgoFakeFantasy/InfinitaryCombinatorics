import MorassCoordinateAgreement

/-! # One bound for every chart domain at a row

Use the same family both for comparison and for the width estimate.
At a successor cardinal use the protected layer on the final
cardinal interval. At a limit cardinal use smaller regular bases.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Morass
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square InfinitaryCombinatorics.Jensen.Fine

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}

variable (I : kpair_convention_l.Interpretation M) in
set_predicate BoundedCharts_d / boundedCharts_m () in M using I :=
  ⟪∀ ω κ θ, Formula.satisfies_isOmega_iff(ω) → ω ∈ κ →
    Formula.satisfies_isRegularCardinal_iff(κ) → hartogs_sat_l(θ,κ) →
    ∃ Q, OrdinalFamily_d(κ,θ,Q) ∧
      ∀ i ∈ κ,
        ∃ d ∈ κ, ∀ F, rd_entry0_sat_l(i,F,Q) →
          ∀ x y, rd_entry0_sat_l(x,y,F) → x ∈ d⟫

def boundedCharts : Sentence := ⟨boundedCharts_m,boundedCharts_m_freeClosed⟩

variable (I : kpair_convention_l.Interpretation M) in
set_predicate PrefixCharts_d / prefixCharts_m () in M using I :=
  ⟪∀ ω κ θ, Formula.satisfies_isOmega_iff(ω) → ω ∈ κ →
    Formula.satisfies_isRegularCardinal_iff(κ) → hartogs_sat_l(θ,κ) →
    ∃ Q, OrdinalFamily_d(κ,θ,Q) ∧ (∀ i, Agree_d(i,Q)) ∧
      ∀ i ∈ κ,
        ∃ d ∈ κ, ∀ F, rd_entry0_sat_l(i,F,Q) →
          ∀ x y, rd_entry0_sat_l(x,y,F) → x ∈ d⟫

def prefixCharts : Sentence := ⟨prefixCharts_m,prefixCharts_m_freeClosed⟩

variable (I : kpair_convention_l.Interpretation M) in
set_predicate FactorCharts_d / factorCharts_m () in M using I :=
  ⟪∀ ω κ θ, Formula.satisfies_isOmega_iff(ω) → ω ∈ κ →
    Formula.satisfies_isRegularCardinal_iff(κ) → hartogs_sat_l(θ,κ) →
    ∃ Q, OrdinalFamily_d(κ,θ,Q) ∧ (∀ i, Agree_d(i,Q)) ∧
      InitialMaps_d(κ,θ,Q) ∧ FactorAgreement_d(κ,θ,Q) ∧
      ∀ i ∈ κ, ∃ d ∈ κ, ∀ F, rd_entry0_sat_l(i,F,Q) →
        ∀ x y, rd_entry0_sat_l(x,y,F) → x ∈ d⟫

def factorCharts : Sentence := ⟨factorCharts_m,factorCharts_m_freeClosed⟩

variable (I : kpair_convention_l.Interpretation M) in
set_predicate CanonicalCharts_d / canonicalCharts_m () in M using I :=
  ⟪∀ ω κ θ, Formula.satisfies_isOmega_iff(ω) → ω ∈ κ →
    Formula.satisfies_isRegularCardinal_iff(κ) → hartogs_sat_l(θ,κ) →
    ∃ Q, OrdinalFamily_d(κ,θ,Q) ∧ (∀ i, Agree_d(i,Q)) ∧
      (∀ i F, rd_entry0_sat_l(i,F,Q) → TraceRead_d(ω,κ,i,F)) ∧
      CoordinateAgreement_d(κ,θ,Q) ∧ InitialMaps_d(κ,θ,Q) ∧ FactorAgreement_d(κ,θ,Q) ∧
      ∀ i ∈ κ, ∃ d ∈ κ, ∀ F, rd_entry0_sat_l(i,F,Q) →
        ∀ x y, rd_entry0_sat_l(x,y,F) → x ∈ d⟫

def canonicalCharts : Sentence := ⟨canonicalCharts_m,canonicalCharts_m_freeClosed⟩

theoremₛ canonicalCharts_models (H : M.Models ZFL) : M.SatisfiesSentence canonicalCharts := by
  let Z := lZF H
  have vl := H.2 _ .constructible
  rw [Structure.satisfiesSentence_iff]
  intro f
  let ρ : Env M 0 := ⟨Fin.elim0,f⟩
  have all := (vl_sat_l (ZF.modelsKP Z) f).mp
    ((Structure.satisfiesSentence_iff M Axioms.vl_axiom).mp vl f)
  have charts := (clubCharts_sat_l (pairs Z) Z.1 ρ).mp
    ((Structure.satisfiesSentence_iff _ _).mp (clubCharts_models H) f)
  apply (canonicalCharts_sat_l (pairs Z) Z.1 ρ).mpr
  intro ω κ θ hw wk reg ht
  have base : Base Z ω κ := ⟨js_zfc_l Z vl,hw,wk,reg⟩
  obtain ⟨μ,mk,interval⟩ := base.intervals
  obtain ⟨J,table⟩ := injection_table Z ht
  obtain ⟨Y,y⟩ := (pairs Z).total θ J
  obtain ⟨_,T,_,layer,yt⟩ := layers_cofinal Z hw all Y
  obtain ⟨tt,jt⟩ := y.mem_l M (layer.tr hw) yt
  obtain ⟨G,g⟩ := failures Z ((few_mem Z mk).strict reg.isCardinal) T
  obtain ⟨C,cat⟩ := catalog Z ht.1 (layer.well hw) (layer.tr hw) jt table
  obtain ⟨S,tag⟩ := (pairs Z).total G C
  obtain ⟨D,rev⟩ := reverse_table Z ht.1 κ
  obtain ⟨K,pair⟩ := (pairs Z).total J D
  obtain ⟨P,pack⟩ := triple_ex Z T S K
  obtain ⟨A,U,L,B,W,E,pu,ku,src,rows,step⟩ := charts ω κ P hw wk reg
  have node := (rows _ _ _ _ _).mp src
  obtain ⟨_,l⟩ := node.2.1
  have arc : Archive Z ω U A := ⟨hw,l.tr hw,fun {_ _ _ _ _} => rows _ _ _ _ _⟩
  have good := arc.good src
  have tu : M.mem T U := by
    obtain ⟨_,_,a⟩ := pack
    exact (a.mem_l M good.tr pu).1
  have mem : M.mem θ U ∧ M.mem J U := ⟨good.tr _ tu _ tt,good.tr _ tu _ jt⟩
  obtain ⟨R,r⟩ := label_set Z base.ord θ U B E P
  obtain ⟨Q,q⟩ := select_charts Z κ U B E P μ R
  have agree := selected_agreement base ht.1 node pack pair table rev r q
  suffices fam : OrdinalFamily_d κ θ Q by
    have read : ∀ i F, Rd_entry_d i F Q → TraceRead_d (pairs Z) ω κ i F :=
      fun _ _ m => selected_read base node layer tu pack pair tag cat rev r q m
    refine ⟨Q,fam,agree,read,coordinate_agreement base fam read,
      selected_initial base node pack pair table rev r q,
      factor_agreement base fam agree,?_⟩
    intro i ik
    classical
    by_cases mi : M.mem μ i
    case neg => exact ⟨μ,mk,fun F m => (mi ((q i F).mp m).2.1).elim⟩
    rcases interval i ik with size|⟨ν,low,nk,small⟩
    case inr =>
      refine ⟨ν,nk,?_⟩
      intro F m x y e
      obtain ⟨_,_,_,u,a⟩ := (r _ _).mp ((q i F).mp m).1
      exact small.ord.transitive _ (a.small_domain base.ord good small low) _
        (a.arrow.2.fn.bound_l e).1
    obtain ⟨_,_,d,dk,b⟩ := image_bound H base layer g node i ik
      ((base.ord.mem ik).transitive _ mi) size
    refine ⟨d,dk,?_⟩
    intro F m x y e
    obtain ⟨n,_,p,pp,X,V,j,h,iso,tr,fix,ki,inv⟩ := (q _ _).mp m
    obtain ⟨tx,sx,_⟩ := hull_triple hw node pack h pp
    have gx := ((full_chart hw node h iso tr).2.1.kpair (by decide) sx tag).1
    obtain ⟨_,_,_,u,a⟩ := (r _ _).mp n
    obtain ⟨uk,arr⟩ := a.arrow
    exact (b p X V j gx tx h iso tr fix ki).2 θ u F (layer.tr hw _ tt) uk arr inv x
      (arr.fn.bound_l e).1
  refine ⟨?_,?_,?_⟩
  · intro β bt
    obtain ⟨p,fp,d⟩ := label_parameters Z hw κ P β
    have sub := d.sub ku pu (good.tr _ mem.1 _ bt)
    obtain ⟨C,c,_,a⟩ := step p fp sub ((d _).mpr (.inl rfl))
    obtainₛ D, cut := ⟪i ∈ C | μ ∈ i⟫
    have club := tail_club Z base.ord mk (Square.club_iff.mpr c) (show Square.Tail_d μ C D from cut)
    refine ⟨D,Square.club_iff.mp club,?_⟩
    intro i id
    obtain ⟨ic,mi⟩ := (cut i).mp id
    obtain ⟨u,F,h,onRow⟩ := label_row_on_hull base ht.1 bt arc d (a _ ic)
    exact ⟨F,(q _ _).mpr ⟨(r _ _).mpr ⟨c.1.1 _ ic,β,bt,u,h⟩,
      mi,p,(d _).mpr (.inr (.inl rfl)),onRow⟩,h.endpoint⟩
  · intro β bt α ab
    obtain ⟨y,yk,get⟩ := capture_via node good
      (fun h m => (packed_tables hw node pack pair h m).1)
      table ku mem.2 (good.tr _ mem.1 _ bt) bt ab
    refine ⟨y,yk,?_⟩
    intro i F yi m e
    obtain ⟨_,_,t,_,a⟩ := (r _ _).mp ((q _ _).mp m).1
    obtain rfl := e.unique a.endpoint Z (ht.1.mem t)
    obtain ⟨X,h,_,c,_⟩ := a
    exact (c.2.2 α).mpr ⟨get i X yi h,.inr ab⟩
  · intro i F m
    obtain ⟨ik,α,at',u,uk,a,e,s,t,c⟩ := r.transition base ht.1 ((q _ _).mp m).1
    exact ⟨ik,α,at',u,uk,a,e,s,t,fun l H y il n => c l H y il ((q _ _).mp n).1⟩

theoremₛ canonicalCharts_derives : Derives ZFL canonicalCharts :=
  of_models (.zf .extensionality) fun _ => canonicalCharts_models

theoremₛ canonicalCharts_in_L_derives : Derives ZF (inL canonicalCharts) :=
  in_L _ fun _ => canonicalCharts_models

theoremₛ factorCharts_models (H : M.Models ZFL) : M.SatisfiesSentence factorCharts := by
  let Z := lZF H
  rw [Structure.satisfiesSentence_iff]
  intro f
  let ρ : Env M 0 := ⟨Fin.elim0,f⟩
  have rows := (canonicalCharts_sat_l (pairs Z) Z.1 ρ).mp
    ((Structure.satisfiesSentence_iff _ _).mp (canonicalCharts_models H) f)
  apply (factorCharts_sat_l (pairs Z) Z.1 ρ).mpr
  intro ω κ θ hw wk reg ht
  obtain ⟨Q,r,a,_,_,c,d,b⟩ := rows ω κ θ hw wk reg ht
  exact ⟨Q,r,a,c,d,b⟩

theoremₛ factorCharts_derives : Derives ZFL factorCharts :=
  of_models (.zf .extensionality) fun _ => factorCharts_models

theoremₛ factorCharts_in_L_derives : Derives ZF (inL factorCharts) :=
  in_L _ fun _ => factorCharts_models

theoremₛ prefixCharts_models (H : M.Models ZFL) : M.SatisfiesSentence prefixCharts := by
  let Z := lZF H
  rw [Structure.satisfiesSentence_iff]
  intro f
  let ρ : Env M 0 := ⟨Fin.elim0,f⟩
  have rows := (factorCharts_sat_l (pairs Z) Z.1 ρ).mp
    ((Structure.satisfiesSentence_iff _ _).mp (factorCharts_models H) f)
  apply (prefixCharts_sat_l (pairs Z) Z.1 ρ).mpr
  intro ω κ θ hw wk reg ht
  obtain ⟨Q,r,a,_,_,b⟩ := rows ω κ θ hw wk reg ht
  exact ⟨Q,r,a,b⟩

theoremₛ prefixCharts_derives : Derives ZFL prefixCharts :=
  of_models (.zf .extensionality) fun _ => prefixCharts_models

theoremₛ prefixCharts_in_L_derives : Derives ZF (inL prefixCharts) :=
  in_L _ fun _ => prefixCharts_models

theoremₛ boundedCharts_models (H : M.Models ZFL) : M.SatisfiesSentence boundedCharts := by
  let Z := lZF H
  rw [Structure.satisfiesSentence_iff]
  intro f
  let ρ : Env M 0 := ⟨Fin.elim0,f⟩
  have rows := (prefixCharts_sat_l (pairs Z) Z.1 ρ).mp
    ((Structure.satisfiesSentence_iff _ _).mp (prefixCharts_models H) f)
  apply (boundedCharts_sat_l (pairs Z) Z.1 ρ).mpr
  intro ω κ θ hw wk reg ht
  obtain ⟨Q,r,_,b⟩ := rows ω κ θ hw wk reg ht
  exact ⟨Q,r,b⟩

theoremₛ boundedCharts_derives : Derives ZFL boundedCharts :=
  of_models (.zf .extensionality) fun _ => boundedCharts_models

theoremₛ boundedCharts_in_L_derives : Derives ZF (inL boundedCharts) :=
  in_L _ fun _ => boundedCharts_models

end InfinitaryCombinatorics.Jensen.Morass
