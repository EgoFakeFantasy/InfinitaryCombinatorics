import Formalizations.MeetingMADNegativeGlobal.NativeCoefficientBook
import MadLower
import SplitTransport
import YesMetaZFC.Model.Forcing.Ground.FiniteSetImage
import YesMetaZFC.SetTheory.Card.ChoiceCardinality

namespace InfinitaryCombinatorics.CountableSupport
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open YesMetaZFC.SetTheory.Ideal
universe u

namespace MADReflection

variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => pairing Z
local_alias "kp" => ZF.modelsKP zf
variable {N : Structure.{u}}

section Images
variable (j : M.Domain → N.Domain) (inj : Function.Injective j)
  (full : ∀ a y, N.mem y (j a) ↔ ∃ x, M.mem x a ∧ j x = y)
include inj full

theorem meetsInf_iff {w X Y : M.Domain} :
    MeetsInf_d N (j w) (j X) (j Y) ↔ MeetsInf_d M w X Y := by
  have mem {a b} : N.mem (j a) (j b) ↔ M.mem a b := image_member_l j inj full
  constructor
  · intro h i hi
    obtain_dep ⟨v,hv,hy,iv⟩ := h _ (mem.mpr hi)
    obtain ⟨x,hx,rfl⟩ := (full X v).mp hv
    exact ⟨x,hx,mem.mp hy,mem.mp iv⟩
  · intro h i hi
    obtain ⟨n,hn,rfl⟩ := (full w i).mp hi
    obtain_dep ⟨x,hx,hy,nx⟩ := h n hn
    exact ⟨j x,mem.mpr hx,mem.mpr hy,mem.mpr nx⟩

omit inj full in
/-- In an internal ZFC model, nonfinite is equivalent to admitting an
injection of the internal natural numbers. -/
theorem omega_le_of_not_finite {w X : M.Domain} (hw : M.IsOmega w)
    (h : ¬ Finite_d pairs w X) : M.CardinalLessOrEqual pairs w X := by
  obtain_dep ⟨k,rep⟩ := ZFC.cardinal_rep_l pairs Z X
  rcases (hw.isOrdinal kp).trichotomy Z.1 rep.1.1
      (KP.difference_exists_d kp) (KP.intersection_exists_d kp w k) with same | wk | kw
  · have eq := Z.1.eq_of_same_members w k same
    subst k
    obtain_dep ⟨f,b⟩ := rep.2
    exact ⟨f,b.1⟩
  · obtain_dep ⟨f,b⟩ := rep.2
    obtain_dep ⟨g,inj⟩ := ZF.exists_inclusionInjection zf pairs
      (rep.1.1.transitive.memberSubset wk)
    exact ZF.exists_compositionInjection zf pairs inj b.1
  · apply False.elim
    apply h
    obtain_dep ⟨f,b⟩ := rep.2.symm zf pairs
    exact ⟨k,kw,f,b.1⟩

theorem card_omega_reflect (C : N.Models ZFC) {w X : M.Domain}
    (hw : M.IsOmega w) (nw : N.IsOmega (j w))
    (h : N.CardinalLessOrEqual (pairing C) (j w) (j X)) :
    M.CardinalLessOrEqual pairs w X := by
  apply omega_le_of_not_finite Z hw
  intro fin
  have f := (image_finite_set_iff_l zf (ZFC.models_zf_l C) j inj full hw nw).mp fin
  obtain_dep ⟨n,hn,k,kj⟩ := f
  obtain_dep ⟨g,gi⟩ := h
  obtain_dep ⟨t,ti⟩ := ZF.exists_compositionInjection (ZFC.models_zf_l C) (pairing C) gi kj
  exact ZF.omega_not_le_finite_l (pairing C) (ZFC.models_zf_l C) nw n hn ⟨t,ti⟩

end Images

variable {w γ κ A H X : M.Domain}

def Enumerates (γ A H : M.Domain) : Prop :=
  M.IsSetFunctionFromTo pairs H γ A ∧ ∀ Y, M.mem Y A → ∃ i, M.mem i γ ∧ Entry_d M i Y H

/-- Every nonempty bounded family has a surjective enumeration allowing
repetitions, so no decision of its exact cardinal is required. -/
theorem enumerate_family (cap : M.CardinalLessOrEqual pairs A γ)
    (ne : ∃ Y, M.mem Y A) : ∃ H, Enumerates Z γ A H := by
  obtain_dep ⟨g,gi⟩ := cap
  obtain ⟨Y₀,hy₀⟩ := ne
  let σ : Env M 1 := (Definable.nilEnv g).push g
  let ψ : BinarySchema 1 := {
    code := closedₛ .forallE (.imp (entry_m .newest (.bound 2) (.bound 3))
      (Formula.extensionalEq .newest (.bound 1))) }
  have rel i Y : ψ.denote σ i Y ↔ ∀ x, Entry_d M x i g → x = Y := by
    simp only [ψ,schema_eval,Formula.satisfies_forall_iff,Formula.satisfies_imp_iff,
      entry_sat_l M Z.1,Formula.satisfies_extensionalEq_iff_eq Z.1]
    rfl
  obtain_dep ⟨H,fn,law⟩ := ZFC.uniformize_formula_l pairs Z ψ σ (X := γ) (Y := A) (by
    intro i hi
    by_cases hit : ∃ Y, Entry_d M Y i g
    · obtain ⟨Y,Yi⟩ := hit
      exact ⟨Y,gi.1.input_mem_of_pairMember Yi,(rel i Y).mpr (fun x xi => gi.2 x Y i xi Yi)⟩
    · exact ⟨Y₀,hy₀,(rel i Y₀).mpr (fun x xi => (hit ⟨x,xi⟩).elim)⟩)
  refine ⟨H,fn,?_⟩
  intro Y hy
  obtain_dep ⟨i,hi,Yi⟩ := gi.1.2.2 Y hy
  obtain_dep ⟨x,_,ix⟩ := fn.2.2 i hi
  exact ⟨i,hi,((rel i x).mp (law i x ix) Y Yi).symm ▸ ix⟩

variable (M : Structure.{u}) in
set_predicate Section_d / section_m (w X i Y) in M :=
  ⟪Y ⊆ w ∧ ∀ n ∈ w, n ∈ Y ↔ ∃ z ∈ X, kpair_sat_l(z,i,n)⟫

variable (M : Structure.{u}) in
set_predicate SectionRange_d / sectionRange_m (w a X B) in M :=
  ⟪∀ Y, Y ∈ B ↔ ∃ i ∈ a, section_sat_l(w,X,i,Y)⟫

include Z in
/-- Section ranges are actual sets in the model, not external collections. -/
theorem section_range_exists (w a X : M.Domain) : ∃ B, SectionRange_d M w a X B := by
  obtain_dep ⟨P,pow⟩ := ZF.exists_powerSet zf w
  obtainₛ B,cut := ⟪Y ∈ P | ∃ i ∈ a, section_sat_l(w,X,i,Y)⟫ using pairs
  refine ⟨B,fun Y => (cut Y).trans ?_⟩
  exact ⟨And.right,fun h => ⟨(pow Y).mpr (h.choose_spec.2.1),h⟩⟩

include Z in
theorem section_exists (w X i : M.Domain) : ∃ Y, Section_d M w X i Y := by
  obtainₛ Y,cut := ⟪n ∈ w | ∃ z ∈ X, kpair_sat_l(z,i,n)⟫ using pairs
  exact ⟨Y,(fun n hn => ((cut n).mp hn).1),fun n hn =>
    (cut n).trans ⟨And.right,fun h => ⟨hn,h⟩⟩⟩

/-- Turn an actual family enumeration into a subset of the index-digit
product. It represents exactly the enumerated sets. -/
theorem graph_exists {P : M.Domain} (prod : M.IsCartesianProduct pairs P γ w)
    (f : Enumerates Z γ A H) (real : ∀ Y, M.mem Y A → M.MemberSubset Y w) :
    ∃ X, M.MemberSubset X P ∧ ∀ i Y, M.mem i γ →
      (Section_d M w X i Y ↔ Entry_d M i Y H) := by
  obtainₛ X,cut := ⟪z ∈ P | ∃ i n Y, kpair_sat_l(z,i,n) ∧ entry_sat_l(i,Y,H) ∧ n ∈ Y⟫ using pairs
  refine ⟨X,(fun z hz => ((cut z).mp hz).1),?_⟩
  intro i Y hi
  constructor
  · intro sec
    obtain_dep ⟨L,hL,il⟩ := f.1.2.2 i hi
    have eq : Y = L := Z.1.eq_of_same_members Y L (fun n => ⟨?_,?_⟩)
    · exact eq ▸ il
    · intro ny
      obtain_dep ⟨z,hz,pair⟩ := (sec.2 n (sec.1 n ny)).mp ny
      obtain_dep ⟨_,i',n',Y',pair',iy',ny'⟩ := (cut z).mp hz
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair pair'
      exact (f.1.1.2 i Y' L iy' il) ▸ ny'
    · intro nl
      obtain_dep ⟨z,pair⟩ := pairs.total i n
      exact (sec.2 n (real L hL n nl)).mpr
        ⟨z,(cut z).mpr ⟨(prod z).mpr ⟨i,hi,n,real L hL n nl,pair⟩,i,n,L,pair,il,nl⟩,pair⟩
  · intro iy
    refine ⟨real Y (f.1.output_mem_of_pairMember iy),fun n hn => ⟨?_,?_⟩⟩
    · intro ny
      obtain_dep ⟨z,pair⟩ := pairs.total i n
      exact ⟨z,(cut z).mpr ⟨(prod z).mpr ⟨i,hi,n,hn,pair⟩,i,n,Y,pair,iy,ny⟩,pair⟩
    · rintro ⟨z,hz,pair⟩
      obtain_dep ⟨_,i',n',L,pair',il,nl⟩ := (cut z).mp hz
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair pair'
      exact (f.1.1.2 i L Y il iy) ▸ nl


variable (M : Structure.{u}) in
set_predicate SeedWitness_d / seedWitness_m (g H n i) in M :=
  ⟪∃ Y, entry_sat_l(n,Y,g) ∧ entry_sat_l(i,Y,H)⟫

/-- A fixed internal countably infinite subfamily is enclosed within
one strict initial segment of any surjective enumeration. -/
theorem seed_bound (hw : M.IsOmega w) (reg : M.IsRegularCardinal pairs γ)
    (lt : M.mem w γ) (mad : MadFamily_d pairs w A) (f : Enumerates Z γ A H) :
    ∃ d, M.mem d γ ∧ ∃ g, M.IsSetInjectionFromTo pairs g w A ∧
      ∀ n Y, Entry_d M n Y g → ∃ i, M.mem i d ∧ Entry_d M i Y H := by
  obtain_dep ⟨g,gi⟩ := mad.1
  let σ := ((Definable.nilEnv g).push g).push H
  let ψ : BinarySchema 2 := {
    code := closedₛ seedWitness_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel n i : ψ.denote σ n i ↔ SeedWitness_d M g H n i := by
    simp only [ψ,schema_eval,seedWitness_sat_l M Z.1]
    rfl
  obtain_dep ⟨h,fn,law⟩ := ZFC.uniformize_formula_l pairs Z ψ σ (X := w) (Y := γ) (by
    intro n hn
    obtain_dep ⟨Y,hy,ny⟩ := gi.1.2.2 n hn
    obtain_dep ⟨i,hi,iy⟩ := f.2 Y hy
    exact ⟨i,hi,(rel n i).mpr ⟨Y,ny,iy⟩⟩)
  obtain_dep ⟨S,ran⟩ := ZF.exists_range_of_setFunction zf pairs fn.1 fn.2.1
  have sub : M.MemberSubset S γ := fun i hi =>
    ((ran i).mp hi).elim fun _ h => fn.output_mem_of_pairMember h
  have refl : M.CardinalLessOrEqual pairs w w := ZF.exists_inclusionInjection zf pairs (fun _ h => h)
  obtain_dep ⟨d,hd,cut⟩ := regular_cut Z reg lt sub
    (small_range Z (hw.isOrdinal kp) refl fn.1 fn.2.1 ran)
  refine ⟨d,hd,g,gi,?_⟩
  intro n Y ny
  obtain_dep ⟨i,_,ni⟩ := fn.2.2 n (gi.1.input_mem_of_pairMember ny)
  obtain_dep ⟨Y',ny',iy'⟩ := (rel n i).mp (law n i ni)
  exact ⟨i,cut i ((ran i).mpr ⟨n,ni⟩),(gi.1.1.2 n Y' Y ny' ny) ▸ iy'⟩

variable (M : Structure.{u}) in
set_predicate Request_d / request_m (w X Y) in M :=
  ⟪infiniteReal_sat_l(w,X) → meetsInf_sat_l(w,X,Y)⟫

/-- In the terminal model a genuine club closes the enumeration under
maximality witnesses from every strictly earlier real layer. -/
theorem witness_club {P F C G : M.Domain}
    (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal pairs w κ)
    (reg : M.IsRegularCardinal pairs γ) (wk : M.mem w κ) (lt : M.mem κ γ)
    (power : M.IsPowerSetOf P w)
    (small : ∀ a, M.mem a γ → ∃ Y, Layer_d M P w F C G a Y ∧
      M.CardinalLessOrEqual pairs Y κ)
    (mad : MadFamily_d pairs w A) (f : Enumerates Z γ A H) :
    ∃ E, Oc_club_d γ E ∧ ∀ a, M.mem a E → ∀ X, InfiniteReal_d M w X →
      (∃ b, M.mem b a ∧ AtStage_d M w F C G X b) →
      ∃ i, M.mem i a ∧ ∃ Y, Entry_d M i Y H ∧ MeetsInf_d M w X Y := by
  let ρ : Env M 1 := (Definable.nilEnv w).push w
  let ψ : BinarySchema 1 := {
    code := closedₛ request_m (.bound 2) (.bound 1) .newest }
  have rel X Y : ψ.denote ρ X Y ↔ Request_d M w X Y := by
    simp only [ψ,schema_eval,request_sat_l M]
    rfl
  have response : ∀ X, M.mem X P →
      ∃ i, M.mem i γ ∧ ∃ Y, Entry_d M i Y H ∧ ψ.denote ρ X Y := by
    intro X _
    by_cases live : InfiniteReal_d M w X
    · obtain_dep ⟨Y,hy,hit⟩ := mad.2.2.2 X live
      obtain_dep ⟨i,hi,iy⟩ := f.2 Y hy
      exact ⟨i,hi,Y,iy,(rel X Y).mpr (fun _ => hit)⟩
    · obtain_dep ⟨i,hi⟩ := reg.isLimitOrdinal.2.1
      obtain_dep ⟨Y,_,iy⟩ := f.1.2.2 i hi
      exact ⟨i,hi,Y,iy,(rel X Y).mpr (fun h => (live h).elim)⟩
  obtain_dep ⟨E,club,close⟩ :=
    EnumTrace.reflection_club Z ψ ρ hw inf reg wk lt small response
  refine ⟨E,club,?_⟩
  intro a ha X live code
  obtain_dep ⟨i,hi,Y,iy,hit⟩ := close a ha X ((power X).mpr live.1) code
  exact ⟨i,hi,Y,iy,(rel X Y).mp hit live⟩

/-- Any actual intermediate family containing all the earlier
enumeration entries is internally MAD as soon as the closed witness
condition holds. The countable seed remains a genuine family. -/
theorem candidate_mad {N : Structure.{u}} (C : N.Models ZFC)
    (j : M.Domain → N.Domain) (inj : Function.Injective j)
    (full : ∀ a y, N.mem y (j a) ↔ ∃ x, M.mem x a ∧ j x = y)
    {w B : M.Domain} {A : N.Domain} (hw : M.IsOmega w) (nw : N.IsOmega (j w))
    (mad : MadFamily_d (pairing C) (j w) A)
    (sub : N.MemberSubset (j B) A)
    (size : N.CardinalLessOrEqual (pairing C) (j w) (j B))
    (meet : ∀ X, InfiniteReal_d M w X → ∃ Y, M.mem Y B ∧ MeetsInf_d N (j w) (j X) (j Y)) :
    MadFamily_d pairs w B := by
  refine ⟨card_omega_reflect Z j inj full C hw nw size,?_ ,?_,?_⟩
  · intro Y hy
    exact (infinite_iff j inj full).mp (mad.2.1 (j Y)
      (sub _ ((image_member_l j inj full).mpr hy)))
  · intro X hx Y hy hits
    exact inj (mad.2.2.1 (j X) (sub _ ((image_member_l j inj full).mpr hx))
      (j Y) (sub _ ((image_member_l j inj full).mpr hy))
      ((meetsInf_iff j inj full).mpr hits))
  · intro X hx
    obtain_dep ⟨Y,hy,hit⟩ := meet X hx
    exact ⟨Y,hy,(meetsInf_iff j inj full).mp hit⟩


/-- A fixed checked element of a simple subset name is present exactly
when one of its genuine coefficient conditions occurs in the generic. -/
theorem simple_checked_mem {D V b N₀ r z s : M.Domain} {U : M.Domain → Prop}
    (O : Cond_order_d M D V D) (gen : Generic_d M D V D U)
    (e : M.Domain → (extension_l M zf D V D U).Domain)
    (inj : Function.Injective e)
    (chk : ∀ a t, Check_d M b a t → Qval_d M D V D U t (e a))
    (simple : Submatrix.Simple_d M b D N₀ r) (cs : Check_d M b z s)
    {X : (extension_l M zf D V D U).Domain}
    (val : Qval_d M D V D U r X) :
    e z ∈ X ↔ ∃ p, Entry_d M s p r ∧ U p := by
  constructor
  · intro h
    obtain_dep ⟨t,p,tp,up,v⟩ := (qval_mem_l O zf gen val).mp h
    obtain_dep ⟨_,i,hi,ci⟩ := Submatrix.simple_entry simple tp
    have eq := inj (qval_unique_l (chk i t ci) v)
    subst i
    have same := check_unique_l M Z.1 (check_ind_l M zf) b z t s ci cs
    exact ⟨p,same ▸ tp,up⟩
  · rintro ⟨p,sp,up⟩
    exact (qval_mem_l O zf gen val).mpr ⟨s,p,sp,up,chk z s cs⟩

/-- Two actual simple names with the same coefficients on every checked
index/digit pair have the same graph bits on that prefix. -/
theorem graph_bits {D V b N₀ N₁ r r' a w : M.Domain} {U : M.Domain → Prop}
    (O : Cond_order_d M D V D) (gen : Generic_d M D V D U) (hb : M.mem b D)
    (e : M.Domain → (extension_l M zf D V D U).Domain)
    (inj : Function.Injective e)
    (full : ∀ a y, y ∈ e a ↔ ∃ x, M.mem x a ∧ e x = y)
    (chk : ∀ a t, Check_d M b a t → Qval_d M D V D U t (e a))
    (small : Submatrix.Simple_d M b D N₀ r')
    (large : Submatrix.Simple_d M b D N₁ r)
    {X X' : (extension_l M zf D V D U).Domain}
    (val : Qval_d M D V D U r X) (val' : Qval_d M D V D U r' X')
    (agree : ∀ i, M.mem i a → ∀ n, M.mem n w → ∀ z, KPair_d M z i n →
      ∀ s p, Check_d M b z s → (Entry_d M s p r' ↔ Entry_d M s p r)) :
    ∀ i, i ∈ e a → ∀ n, n ∈ e w →
      ∀ z, KPair_d (extension_l M zf D V D U) z i n → (z ∈ X' ↔ z ∈ X) := by
  intro i hi n hn z pair
  obtain ⟨i',hi',rfl⟩ := (full a i).mp hi
  obtain ⟨n',hn',rfl⟩ := (full w n).mp hn
  obtain_dep ⟨z',pair'⟩ := pairs.total i' n'
  have eq := kpair_unique_l _ (extension_ext_l O zf gen) pair (image_kpair_l e full pair')
  subst z
  obtain_dep ⟨s,cs,_⟩ := zf_check_l M zf hb z'
  rw [simple_checked_mem Z O gen e inj chk small cs val',
      simple_checked_mem Z O gen e inj chk large cs val]
  exact exists_congr (fun p => and_congr (agree i' hi' n' hn' z' pair' s p cs) Iff.rfl)

include Z in
/-- Section preservation between genuine prefix and final graphs,
including all newly quantified reals in the prefix. -/
theorem section_transport (C : N.Models ZFC)
    (j : M.Domain → N.Domain) (inj : Function.Injective j)
    (full : ∀ a y, N.mem y (j a) ↔ ∃ x, M.mem x a ∧ j x = y)
    {w X' i Y : M.Domain} {X : N.Domain}
    (bits : ∀ n, N.mem n (j w) → ∀ z,
      KPair_d N z (j i) n → (N.mem z (j X') ↔ N.mem z X)) :
    Section_d M w X' i Y ↔ Section_d N (j w) X (j i) (j Y) := by
  have mem {a b : M.Domain} : N.mem (j a) (j b) ↔ M.mem a b := image_member_l j inj full
  have eqn n (hn : M.mem n w) :
      (∃ z, M.mem z X' ∧ KPair_d M z i n) ↔
      (∃ z, N.mem z X ∧ KPair_d N z (j i) (j n)) := by
    obtain_dep ⟨z,pair⟩ := pairs.total i n
    have tag := image_kpair_l j full pair
    constructor
    · rintro ⟨z',hz',pair'⟩
      have eq := kpair_unique_l M Z.1 pair' pair
      subst z'
      exact ⟨j z,(bits (j n) (mem.mpr hn) _ tag).mp (mem.mpr hz'),tag⟩
    · rintro ⟨z',hz',pair'⟩
      have eq := kpair_unique_l N C.1 pair' tag
      subst z'
      exact ⟨z,mem.mp ((bits (j n) (mem.mpr hn) _ tag).mpr hz'),pair⟩
  constructor
  · intro h
    refine ⟨(subset_iff j inj full).mpr h.1,?_⟩
    intro n hn
    obtain ⟨k,hk,rfl⟩ := (full w n).mp hn
    exact mem.trans ((h.2 k hk).trans (eqn k hk))
  · intro h
    refine ⟨(subset_iff j inj full).mp h.1,?_⟩
    intro n hn
    exact mem.symm.trans ((h.2 (j n) (mem.mpr hn)).trans (eqn n hn).symm)

include Z in
/-- The actual range of the decoded prefix graph is exactly the image
of the indicated initial segment of the final family enumeration. -/
theorem section_range_image (C : N.Models ZFC)
    (j : M.Domain → N.Domain) (inj : Function.Injective j)
    (full : ∀ a y, N.mem y (j a) ↔ ∃ x, M.mem x a ∧ j x = y)
    {a w X' B : M.Domain} {X H : N.Domain}
    (bits : ∀ i, N.mem i (j a) → ∀ n, N.mem n (j w) → ∀ z,
      KPair_d N z i n → (N.mem z (j X') ↔ N.mem z X))
    (ranges : SectionRange_d M w a X' B)
    (graph : ∀ i Y, N.mem i (j a) →
      (Section_d N (j w) X i Y ↔ Entry_d N i Y H))
    (functional : ∀ i Y Z, Entry_d N i Y H → Entry_d N i Z H → Y = Z) :
    ∀ Y, N.mem Y (j B) ↔ ∃ i, N.mem i (j a) ∧ Entry_d N i Y H := by
  intro Y
  constructor
  · intro h
    obtain ⟨y,hy,rfl⟩ := (full B Y).mp h
    obtain_dep ⟨i,hi,sec⟩ := (ranges y).mp hy
    have ji := (image_member_l j inj full).mpr hi
    exact ⟨j i,ji,(graph (j i) (j y) ji).mp
      ((section_transport Z C j inj full (bits (j i) ji)).mp sec)⟩
  · rintro ⟨i,hi,iy⟩
    obtain ⟨a',ha',rfl⟩ := (full a i).mp hi
    obtain_dep ⟨y,sec⟩ := section_exists Z w X' a'
    have js := (section_transport Z C j inj full (bits (j a') hi)).mp sec
    have hit := (graph (j a') (j y) hi).mp js
    have eq := functional _ _ _ hit iy
    exact (full B Y).mpr ⟨y,(ranges y).mpr ⟨a',ha',sec⟩,eq⟩


variable {ω δ F K b α B R D V r r' N₀ N₁ : M.Domain} {U : M.Domain → Prop}
local_alias "later" => extension_l M zf D V D U
local_alias "prior" => extension_l M zf B R B (fun p => M.mem p B ∧ U p)

/-- At a genuine closed, tall prefix, the decoded ground graph is an
internal infinite MAD contained in the terminal family. All maps and
intermediate models are the actual prefix quotient. -/
theorem reflected_candidate
    (hw : M.IsOmega ω) (sys : Row_system_d pairs δ F K b)
    (supp : Row_system_supp_d pairs true ω F)
    (pr : ∀ a B R, Entry_d M a B F → Entry_d M a R K → Proper_d pairs ω B R B)
    (ord : M.IsOrdinal γ) (ha : M.mem α γ)
    (hb : Entry_d M α B F) (hr : Entry_d M α R K)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K)
    (gen : Generic_d M D V D U) (ez : (later).Models ZFC)
    (e : M.Domain → (later).Domain)
    (chk : ∀ a s, Check_d M b a s → Qval_d M D V D U s (e a))
    (full : ∀ a y, y ∈ e a ↔ ∃ x, M.mem x a ∧ e x = y) (inj : Function.Injective e)
    (nat : (later).IsOmega (e ω))
    (tall : Tall_d (pairing ez) (e ω) (e α))
    {C G : (later).Domain} (table : StageCodes Z γ F K ω e C G)
    {A H X : (later).Domain} (mad : MadFamily_d (pairing ez) (e ω) A)
    (f : Enumerates ez (e γ) A H)
    (graph : ∀ i Y, i ∈ e γ → (Section_d (later) (e ω) X i Y ↔ Entry_d (later) i Y H))
    (small : Submatrix.Simple_d M b B N₀ r') (large : Submatrix.Simple_d M b D N₁ r)
    (val : Qval_d M D V D U r X)
    (agree : ∀ i, M.mem i α → ∀ n, M.mem n ω → ∀ z, KPair_d M z i n →
      ∀ s p, Check_d M b z s → (Entry_d M s p r' ↔ Entry_d M s p r))
    (closed : ∀ X, InfiniteReal_d (later) (e ω) X →
      (∃ ξ, ξ ∈ e α ∧ AtStage_d (later) (e ω) (e F) C G X ξ) →
      ∃ i, i ∈ e α ∧ ∃ Y, Entry_d (later) i Y H ∧ MeetsInf_d (later) (e ω) X Y)
    (seed : ∃ g, (later).IsSetInjectionFromTo (pairing ez) g (e ω) A ∧
      ∀ n Y, Entry_d (later) n Y g → ∃ i, i ∈ e α ∧ Entry_d (later) i Y H) :
    ∃ j, ∃ h : PrefixMap Z B R D V U j,
      ∃ (f₀ : M.Domain → (prior).Domain),
        (∀ a s, Check_d M b a s → Qval_d M B R B (fun p => M.mem p B ∧ U p) s (f₀ a)) ∧
        (∀ a, j (f₀ a) = e a) ∧ (prior).IsOmega (f₀ ω) ∧
      ∃ X' A', Qval_d M B R B (fun p => M.mem p B ∧ U p) r' X' ∧
        SectionRange_d (prior) (f₀ ω) (f₀ α) X' A' ∧
        MadFamily_d (pairing h.zfc) (f₀ ω) A' ∧ (later).MemberSubset (j A') A := by
  have row := sys.stages α B R hb hr
  have last := sys.stages γ D V hd hv
  have link := sys.links α γ B R D V hb hr hd hv (ord.transitive.memberSubset ha)
  obtain_dep ⟨j,h⟩ := prefix_model Z row.order last.order link gen
  obtain_dep ⟨p,hp⟩ := h.generic.inhabited
  have gb := h.generic.upward p b hp row.base (row.top p (h.generic.proper p hp).1)
  obtain_dep ⟨f₀,check,fAll,fInj⟩ := check_map_l row.order zf h.generic gb
  have z₀ := ZFC.models_zf_l h.zfc
  have nat₀ := image_omega_l (hEN := z₀.1) f₀ fInj fAll zf
    (internal_foundation_l row.order zf h.generic) hw
    (fun Y => KP.difference_exists_d (ZF.modelsKP z₀) Y (f₀ ω))
  have comm a : j (f₀ a) = e a := by
    obtain_dep ⟨s,cs,_⟩ := zf_check_l M zf row.base a
    exact qval_unique_l (h.names _ _ (check a s cs)) (chk a s cs)
  obtain_dep ⟨X',vx'⟩ := name_value_l (R := R) (z := B) (U := fun p => M.mem p B ∧ U p)
    (Submatrix.simple_name Z row.base small)
  have wide : Submatrix.Simple_d M b D N₀ r' := by
    intro x hx
    obtain_dep ⟨s,p,hp,tag,i,hi,cs⟩ := small x hx
    exact ⟨s,p,link.mem p hp,tag,i,hi,cs⟩
  have bit := graph_bits Z last.order gen last.base e inj full chk wide large val (h.names _ _ vx') agree
  obtain_dep ⟨A',ranges⟩ := section_range_exists h.zfc (f₀ ω) (f₀ α) X'
  have all (i Y : (later).Domain) (hi : i ∈ j (f₀ α)) :
      Section_d (later) (j (f₀ ω)) X i Y ↔ Entry_d (later) i Y H := by
    rw [comm] at hi ⊢
    obtain ⟨a,ha',rfl⟩ := (full α i).mp hi
    exact graph (e a) Y ((image_member_l e inj full).mpr (ord.transitive α ha a ha'))
  have bit' i (hi : i ∈ j (f₀ α)) n (hn : n ∈ j (f₀ ω)) z (pair : KPair_d (later) z i n) :
      z ∈ j X' ↔ z ∈ X := by
    rw [comm] at hi hn
    exact bit i hi n hn z pair
  have ran := section_range_image h.zfc ez j h.injective h.full bit' ranges all f.1.1.2
  have sub : (later).MemberSubset (j A') A := fun Y hY =>
    f.1.output_mem_of_pairMember ((ran Y).mp hY).choose_spec.2
  obtain_dep ⟨g,gi,grows⟩ := seed
  have size : (later).CardinalLessOrEqual (pairing ez) (j (f₀ ω)) (j A') := by
    rw [comm]
    refine ⟨g,⟨⟨gi.1.1,gi.1.2.1,?_⟩,gi.2⟩⟩
    intro n hn
    obtain_dep ⟨Y,hy,ny⟩ := gi.1.2.2 n hn
    obtain_dep ⟨i,hi,iy⟩ := grows n Y ny
    exact ⟨Y,(ran Y).mpr ⟨i,(comm α).symm ▸ hi,iy⟩,ny⟩
  have early := RowTrace.tall_pull Z ez e inj full (ord.mem ha) tall
  have nfinal : (later).IsOmega (j (f₀ ω)) := (comm ω).symm ▸ nat
  have mad' : MadFamily_d (pairing ez) (j (f₀ ω)) A := (comm ω).symm ▸ mad
  have result := candidate_mad h.zfc ez j h.injective h.full nat₀ nfinal mad' sub size (by
    intro Y live
    have live' := (infinite_iff j h.injective h.full).mpr live
    rw [comm] at live'
    obtain_dep ⟨i,hi,Y',iy,hit⟩ := closed _ live'
      (RowTrace.continuous Z hw sys supp (pr α B R hb hr) early hb hr h ord ha
        e chk full table live'.1)
    obtain ⟨x,hx,rfl⟩ := (h.full A' Y').mp ((ran Y').mpr ⟨i,(comm α).symm ▸ hi,iy⟩)
    exact ⟨x,hx,(comm ω).symm ▸ hit⟩)
  exact ⟨j,h,f₀,check,comm,nat₀,X',A',vx',ranges,result,sub⟩

#print axioms meetsInf_iff
#print axioms omega_le_of_not_finite
#print axioms card_omega_reflect
#print axioms enumerate_family
#print axioms section_range_exists
#print axioms section_exists
#print axioms graph_exists
#print axioms seed_bound
#print axioms witness_club
#print axioms candidate_mad
#print axioms simple_checked_mem
#print axioms graph_bits
#print axioms section_transport
#print axioms section_range_image
#print axioms reflected_candidate
end MADReflection
end InfinitaryCombinatorics.CountableSupport
