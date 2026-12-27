import Formalizations.MeetingMADNegativeGlobal.NativeIndexedPreservation
import YesMetaZFC.SetTheory.CumulativeOmega
import YesMetaZFC.Model.SetTheory.Internal.FiniteSubsetImage
import SlalomTests

namespace InfinitaryCombinatorics.CountableSupport
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
namespace PacketMenus

variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => pairing Z
local_alias "kp" => ZF.modelsKP zf
open Narrow

variable (I : kpair_convention_l.Interpretation M) in
set_predicate LocalCode_d / localCode_m (w k i t) in M using I :=
  ⟪∃ d f m P, d ∈ w ∧ kpair_sat_l(t,d,f) ∧ entry_sat_l(i,m,k) ∧
    Formula.satisfies_isPowerSet_iff(P,m) ∧
    Formula.satisfies_isInjectionFromTo_iff(f,P,d)⟫

variable (M : Structure.{u}) in
set_predicate Decode_d / decode_m (D i y B) in M :=
  ⟪∃ t d f, entry_sat_l(i,t,D) ∧ kpair_sat_l(t,d,f) ∧ entry_sat_l(B,y,f)⟫

variable (M : Structure.{u}) in
set_predicate AlphabetValue_d / alphabetValue_m (D i d) in M :=
  ⟪∃ t f, entry_sat_l(i,t,D) ∧ kpair_sat_l(t,d,f)⟫

variable {w k a D h : M.Domain}

def CodeBook (w k a D : M.Domain) : Prop :=
  Positive_d pairs w a ∧ M.IsSetFunction pairs D ∧
  ∀ i, M.mem i w → ∃ t d f m P,
    Entry_d M i t D ∧ KPair_d M t d f ∧ Entry_d M i d a ∧ Entry_d M i m k ∧
    M.IsPowerSetOf P m ∧ M.IsSetInjectionFromTo pairs f P d

/-- Choose an actual finite alphabet and injective code for every
finite source row, all in the original model. -/
theorem codeBook_exists (hw : M.IsOmega w) (fk : M.IsSetFunctionFromTo pairs k w w) :
    ∃ a D, CodeBook Z w k a D := by
  let ρ := ((Definable.nilEnv w).push w).push k
  let ψ : BinarySchema 2 := {code := closedₛ localCode_m (.bound 3) (.bound 2) (.bound 1) .newest}
  have rel i t : ψ.denote ρ i t ↔ LocalCode_d pairs w k i t := by
    simp only [ψ,schema_eval,localCode_sat_l pairs Z.1]
    rfl
  obtain_dep ⟨V,D,fn,law⟩ := ZFC.collect_choice_l pairs Z ψ ρ w (by
    intro i hi
    obtain_dep ⟨m,hm,im⟩ := fk.2.2 i hi
    obtain_dep ⟨P,pow⟩ := ZF.exists_powerSet zf m
    have fin : Finite_d pairs w m := ⟨m,hm,ZF.exists_inclusionInjection zf pairs (fun _ h => h)⟩
    obtain_dep ⟨d,hd,f,fi⟩ := ZF.finite_power_l zf pairs hw fin pow
    obtain_dep ⟨t,pair⟩ := pairs.total d f
    exact ⟨t,(rel i t).mpr ⟨d,f,m,P,hd,pair,im,pow,fi⟩⟩)
  let σ := (Definable.nilEnv D).push D
  let θ : BinarySchema 1 := {code := closedₛ alphabetValue_m (.bound 2) (.bound 1) .newest}
  have read i d : θ.denote σ i d ↔ AlphabetValue_d M D i d := by
    simp only [θ,schema_eval,alphabetValue_sat_l M Z.1]
    rfl
  obtain_dep ⟨a,af,choice⟩ := ZFC.uniformize_formula_l pairs Z θ σ (X := w) (Y := w) (by
    intro i hi
    obtain_dep ⟨t,entry⟩ := (fn.2.1 i).mp hi
    obtain_dep ⟨d,f,m,P,hd,pair,im,pow,fi⟩ := (rel i t).mp (law i t entry)
    exact ⟨d,hd,(read i d).mpr ⟨t,f,entry,pair⟩⟩)
  have data i (hi : M.mem i w) : ∃ t d f m P,
      Entry_d M i t D ∧ KPair_d M t d f ∧ Entry_d M i d a ∧ Entry_d M i m k ∧
      M.IsPowerSetOf P m ∧ M.IsSetInjectionFromTo pairs f P d := by
    obtain_dep ⟨d,_,id⟩ := af.2.2 i hi
    obtain_dep ⟨t,f,entry,pair⟩ := (read i d).mp (choice i d id)
    obtain_dep ⟨d',f',m,P,_,pair',im,pow,fi⟩ := (rel i t).mp (law i t entry)
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair pair'
    exact ⟨t,d,f,m,P,entry,pair,id,im,pow,fi⟩
  refine ⟨a,D,⟨af,?_⟩,fn.1,data⟩
  intro i d id
  obtain_dep ⟨t,d',f,m,P,entry,pair,id',im,pow,fi⟩ := data i (af.input_mem_of_pairMember id)
  have eq := af.1.2 i d d' id id'
  subst d'
  obtain_dep ⟨zero,empty,_⟩ := hw.1.1
  obtain_dep ⟨v,hv,_⟩ := fi.1.2.2 zero ((pow zero).mpr (fun x hx => (empty x hx).elim))
  exact ⟨v,hv⟩

/-- Each code has at most one decoded subset of its finite row. -/
theorem decoded_unique (book : CodeBook Z w k a D)
    {i y B C : M.Domain}
    (hB : Decode_d M D i y B) (hC : Decode_d M D i y C)
    (hi : M.mem i w) : B = C := by
  obtain_dep ⟨t,d,f,m,P,it,pair,id,im,pow,fi⟩ := book.2.2 i hi
  obtain_dep ⟨t',d',f',it',pair',entry⟩ := hB
  have same := book.2.1.2 i t' t it' it
  subst t'
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair pair'
  obtain_dep ⟨t',d',f',it',pair',entry'⟩ := hC
  have same := book.2.1.2 i t' t it' it
  subst t'
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair pair'
  exact fi.2 B C y entry entry'

/-- The ground dictionary decodes every subset of a finite source row,
and all its code values lie in the chosen finite alphabet. -/
theorem code_value (book : CodeBook Z w k a D) {i m B : M.Domain}
    (hi : M.mem i w) (im : Entry_d M i m k) (fk : M.IsSetFunctionFromTo pairs k w w)
    (sub : M.MemberSubset B m) :
    ∃ d y, Entry_d M i d a ∧ M.mem y d ∧ Decode_d M D i y B := by
  obtain_dep ⟨t,d,f,m',P,it,pair,id,im',pow,fi⟩ := book.2.2 i hi
  have eq := fk.1.2 i m m' im im'
  subst m'
  obtain_dep ⟨y,hy,By⟩ := fi.1.2.2 B ((pow B).mpr sub)
  exact ⟨d,y,id,hy,t,d,f,it,pair,By⟩


theorem decoded_subset (book : CodeBook Z w k a D) {i y B m : M.Domain}
    (hi : M.mem i w) (im : Entry_d M i m k)
    (fk : M.IsSetFunctionFromTo pairs k w w) (code : Decode_d M D i y B) :
    M.MemberSubset B m := by
  obtain_dep ⟨t,d,f,m',P,it,pair,id,im',pow,fi⟩ := book.2.2 i hi
  obtain_dep ⟨t',d',f',it',pair',entry⟩ := code
  have same := book.2.1.2 i t' t it' it
  subst t'
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair pair'
  have eq := fk.1.2 i m m' im im'
  subst m'
  exact (pow B).mp (fi.1.input_mem_of_pairMember entry)

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Menu_d / menu_m (w k h S) in M using I :=
  ⟪(∀ z ∈ S, ∃ i ∈ w, ∃ B m, kpair_sat_l(z,i,B) ∧ entry_sat_l(i,m,k) ∧ B ⊆ m) ∧
    ∀ i d, entry_sat_l(i,d,h) → ∃ R,
      (∀ B, B ∈ R ↔ entry_sat_l(i,B,S)) ∧ Formula.satisfies_cardinalLessOrEqual_iff(R,d)⟫

variable (M : Structure.{u}) in
set_predicate MenuDecode_d / menuDecode_m (D s i B) in M :=
  ⟪∃ y, entry_sat_l(i,y,s) ∧ decode_sat_l(D,i,y,B)⟫

variable (M : Structure.{u}) in
set_predicate MenuIndex_d / menuIndex_m (D T i B j) in M :=
  ⟪∃ y, entry_sat_l(j,y,T) ∧ decode_sat_l(D,i,y,B)⟫

/-- Decode an ordinary old numeric slalom into the finite menus of
subsets of the source rows, preserving its actual cardinal width. -/
theorem menu_decode (hw : M.IsOmega w)
    (fk : M.IsSetFunctionFromTo pairs k w w)
    (bh : Budget_d pairs w h)
    (book : CodeBook Z w k a D) {s : M.Domain} (fit : Fits_d pairs w a h s) :
    ∃ S, Menu_d pairs w k h S ∧
      ∀ i B, M.mem i w → (Entry_d M i B S ↔ MenuDecode_d M D s i B) := by
  obtain_dep ⟨P,pow⟩ := ZF.exists_powerSet zf w
  obtain_dep ⟨U,prod⟩ := ZF.exists_cartesianProduct zf pairs w P
  obtainₛ S,law := ⟪z ∈ U | ∃ i B, kpair_sat_l(z,i,B) ∧ menuDecode_sat_l(D,s,i,B)⟫ using pairs
  have entry' i B (hi : M.mem i w) : Entry_d M i B S ↔ MenuDecode_d M D s i B := by
    constructor
    · rintro ⟨z,key,hz⟩
      obtain_dep ⟨_,i',B',pair,dec⟩ := (law z).mp hz
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M key pair
      exact dec
    · rintro ⟨y,iy,dec⟩
      obtain_dep ⟨m,hm,im⟩ := fk.2.2 i hi
      have sub := decoded_subset Z book hi im fk dec
      have Bp := (pow B).mpr (fun x hx => (hw.isOrdinal kp).transitive m hm x (sub x hx))
      obtain_dep ⟨z,key⟩ := pairs.total i B
      exact ⟨z,key,(law z).mpr ⟨(prod z).mpr ⟨i,hi,B,Bp,key⟩,i,B,key,y,iy,dec⟩⟩
  refine ⟨S,⟨?_,?_⟩,entry'⟩
  · intro z hz
    obtain_dep ⟨i,hi,B,hB,key⟩ := (prod z).mp ((law z).mp hz).1
    obtain_dep ⟨_,i',B',key',y,iy,dec⟩ := (law z).mp hz
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M key key'
    obtain_dep ⟨m,_,im⟩ := fk.2.2 i hi
    exact ⟨i,hi,B,m,key,im,decoded_subset Z book hi im fk dec⟩
  · intro i d id
    have hi := bh.1.1.input_mem_of_pairMember id
    obtain_dep ⟨m,_,im⟩ := book.1.1.2.2 i hi
    obtain_dep ⟨T,fn,listed⟩ := fit.2 i d m id im
    obtainₛ R,cut := ⟪B ∈ P | entry_sat_l(i,B,S)⟫ using pairs
    have row B : M.mem B R ↔ Entry_d M i B S := by
      refine (cut B).trans ⟨And.right,?_⟩
      rintro h
      obtain_dep ⟨z,key,hz⟩ := h
      obtain_dep ⟨i',hi',B',bp,key'⟩ := (prod z).mp ((law z).mp hz).1
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M key key'
      exact ⟨bp,z,key,hz⟩
    let ρ := (((Definable.nilEnv D).push D).push T).push i
    let ψ : BinarySchema 3 := {code := closedₛ menuIndex_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
    have rel B j : ψ.denote ρ B j ↔ MenuIndex_d M D T i B j := by
      simp only [ψ,schema_eval,menuIndex_sat_l M Z.1]
      rfl
    obtain_dep ⟨g,gf,pick⟩ := ZFC.uniformize_formula_l pairs Z ψ ρ (X := R) (Y := d) (by
      intro B hB
      obtain_dep ⟨y,iy,dec⟩ := (entry' i B hi).mp ((row B).mp hB)
      obtain_dep ⟨j,jy⟩ := listed y iy
      exact ⟨j,fn.input_mem_of_pairMember jy,(rel B j).mpr ⟨y,jy,dec⟩⟩)
    refine ⟨R,row,g,gf,?_⟩
    intro B C j Bj Cj
    obtain_dep ⟨y,jy,decB⟩ := (rel B j).mp (pick B j Bj)
    obtain_dep ⟨z,jz,decC⟩ := (rel C j).mp (pick C j Cj)
    have eq := fn.1.2 j y z jy jz
    subst z
    exact decoded_unique Z book decB decC hi

section Embedding
variable {N : Structure.{u}} (C : N.Models ZFC) (e : M.Domain → N.Domain)
    (inj : Function.Injective e)
    (full : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
include Z C inj full

theorem image_decode {D i y B : M.Domain} (code : Decode_d M D i y B) :
    Decode_d N (e D) (e i) (e y) (e B) := by
  obtain_dep ⟨t,d,f,it,pair,By⟩ := code
  have edge := image_entry_iff_l e inj full (KP.exists_pair kp) C.1
  exact ⟨e t,e d,e f,(edge _ _ _).mp it,image_kpair_l e full pair,(edge _ _ _).mp By⟩

theorem reflect_decode (book : CodeBook Z w k a D) {i y B : M.Domain}
    (hi : M.mem i w) (code : Decode_d N (e D) (e i) (e y) (e B)) :
    Decode_d M D i y B := by
  obtain_dep ⟨t,d,f,m,P,it,pair,id,im,pow,fi⟩ := book.2.2 i hi
  obtain_dep ⟨t',d',f',it',pair',entry'⟩ := code
  obtain_dep ⟨i',t₀,it₀,eqi,rfl⟩ := image_entry_pull_l kp C.1 e inj full it'
  have ei := inj eqi
  subst i'
  have eq := book.2.1.2 i t₀ t it₀ it
  subst t₀
  obtain ⟨rfl,rfl⟩ := kpair_injective_l N pair' (image_kpair_l e full pair)
  exact ⟨t,d,f,it,pair,(image_entry_iff_l e inj full (KP.exists_pair kp) C.1 _ _ _).mpr entry'⟩

/-- A literal finite menu and each of its finite width bounds are
preserved by the full check image, including new evaluation indices. -/
theorem image_menu {S : M.Domain} (menu : Menu_d pairs w k h S) :
    Menu_d (pairing C) (e w) (e k) (e h) (e S) := by
  have edge := image_entry_iff_l e inj full (KP.exists_pair kp) C.1
  have mem {i j : M.Domain} : N.mem (e i) (e j) ↔ M.mem i j :=
    image_member_l e inj full
  refine ⟨?_,?_⟩
  · intro z hz
    obtain ⟨z₀,hz₀,rfl⟩ := (full S z).mp hz
    obtain_dep ⟨i,hi,B,m,key,im,sub⟩ := menu.1 z₀ hz₀
    exact ⟨e i,mem.mpr hi,e B,e m,image_kpair_l e full key,
      (edge _ _ _).mp im,fun x hx => by
        obtain ⟨x₀,hx₀,rfl⟩ := (full B x).mp hx
        exact mem.mpr (sub x₀ hx₀)⟩
  · intro i d id
    obtain_dep ⟨i₀,d₀,id₀,rfl,rfl⟩ := image_entry_pull_l kp C.1 e inj full id
    obtain_dep ⟨R,row,f,fi⟩ := menu.2 i₀ d₀ id₀
    refine ⟨e R,?_,e f,?_⟩
    · intro B
      constructor
      · intro hB
        obtain ⟨B₀,hB₀,rfl⟩ := (full R B).mp hB
        exact (edge _ _ _).mp ((row B₀).mp hB₀)
      · intro hB
        obtain_dep ⟨i₁,B₀,ib,eq,rfl⟩ := image_entry_pull_l kp C.1 e inj full hB
        have eq₁ := inj eq
        subst i₁
        exact mem.mpr ((row B₀).mpr ib)
    · exact image_injection_l e inj full fi
end Embedding


variable (M : Structure.{u}) in
set_predicate CodeTrace_d / codeTrace_m (a D T i y) in M :=
  ⟪(∀ d, entry_sat_l(i,d,a) → y ∈ d) ∧ ∃ B, entry_sat_l(i,B,T) ∧ decode_sat_l(D,i,y,B)⟫

/-- A new row-hit sequence on the fixed ground finite alphabets is captured
by one menu in the original ground, with the specified ground widths.
The alphabets may consist of all subsets of the actual finite rows. -/
theorem capture_packet_menu {N : Structure.{u}} (C : N.Models ZFC)
    (e : M.Domain → N.Domain) (inj : Function.Injective e)
    (full : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    {X : M.Domain} (hw : M.IsOmega w) (nat : N.IsOmega (e w))
    (fk : M.IsSetFunctionFromTo pairs k w w) (bh : Budget_d pairs w h)
    (family : Tests_d pairs w X) (captured : Captured_d (pairing C) (e w) (e X))
    (T : N.Domain)
    (hits : ∀ i, N.mem i (e w) → ∃ B, Entry_d N i B T ∧
      ∀ m, Entry_d N i m (e k) → N.MemberSubset B m)
    (unique : ∀ i B C, Entry_d N i B T → Entry_d N i C T → B = C) :
    ∃ S, Menu_d pairs w k h S ∧
      ∀ i B, N.mem i (e w) → Entry_d N i B T → Entry_d N i B (e S) := by
  obtain_dep ⟨a,D,book⟩ := codeBook_exists Z hw fk
  let zn := ZFC.models_zf_l C
  have mem {i j : M.Domain} : N.mem (e i) (e j) ↔ M.mem i j := image_member_l e inj full
  have edge := image_entry_iff_l e inj full (KP.exists_pair kp) C.1
  let σ := (((Definable.nilEnv (e a)).push (e a)).push (e D)).push T
  let θ : BinarySchema 3 := {
    code := closedₛ codeTrace_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel i y : θ.denote σ i y ↔ CodeTrace_d N (e a) (e D) T i y := by
    simp only [θ,schema_eval,codeTrace_sat_l N C.1]
    rfl
  obtain_dep ⟨f,fn,law⟩ := ZFC.uniformize_formula_l (pairing C) C θ σ (X := e w) (Y := e w) (by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := (full w i).mp hi
    obtain_dep ⟨m,hm,jm⟩ := fk.2.2 j hj
    obtain_dep ⟨B,jB,sub⟩ := hits (e j) hi
    obtain_dep ⟨B₀,sb,rfl⟩ := image_finite_subset_pull_l zf zn e inj full hw nat hm
      (sub (e m) ((edge _ _ _).mp jm))
    obtain_dep ⟨d,y,jd,hy,code⟩ := code_value Z book hj jm fk sb
    have yd := (hw.isOrdinal kp).transitive d (book.1.1.output_mem_of_pairMember jd) y hy
    refine ⟨e y,mem.mpr yd,(rel (e j) (e y)).mpr ⟨?_,e B₀,jB,image_decode Z C e inj full code⟩⟩
    intro d' id'
    obtain_dep ⟨i',d₀,id₀,ei,rfl⟩ := image_entry_pull_l kp C.1 e inj full id'
    have same := inj ei
    subst i'
    exact (book.1.1.1.2 j d d₀ jd id₀) ▸ mem.mpr hy)
  have lt : Bounding.Lt_d N f (e a) := fun i y d iy id => ((rel i y).mp (law i y iy)).1 d id
  obtain_dep ⟨W,space⟩ := Narrow.space Z w a h
  have test := (family a W).mpr ⟨book.1,h,bh,space⟩
  obtain_dep ⟨s',hs',caught⟩ := captured (e a) (e W) ((edge _ _ _).mp test) f fn lt
  obtain ⟨s,hs,rfl⟩ := (full W s').mp hs'
  obtain_dep ⟨S,menu,dec⟩ := menu_decode Z hw fk bh book ((space s).mp hs)
  refine ⟨S,menu,?_⟩
  intro i B hi iB
  obtain_dep ⟨y,hy,iy⟩ := fn.2.2 i hi
  obtain_dep ⟨B',iB',code⟩ := ((rel i y).mp (law i y iy)).2
  have eq := unique i B' B iB' iB
  subst B'
  obtain ⟨j,hj,rfl⟩ := (full w i).mp hi
  obtain ⟨y₀,hy₀,rfl⟩ := (full w y).mp hy
  obtain_dep ⟨m,hm,jm⟩ := fk.2.2 j hj
  obtain_dep ⟨B',iB',sub⟩ := hits (e j) hi
  have eq := unique _ B' B iB' iB
  subst B'
  obtain_dep ⟨B₀,sb,rfl⟩ := image_finite_subset_pull_l zf zn e inj full hw nat hm
    (sub (e m) ((edge _ _ _).mp jm))
  have js : Entry_d M j y₀ s := (edge _ _ _).mpr (iy.elim fun p h => ⟨p,h.1,caught p h.2⟩)
  exact (edge _ _ _).mp ((dec j B₀ hj).mpr
    ⟨y₀,js,reflect_decode Z C e inj full book hj code⟩)

#print axioms codeBook_exists
#print axioms decoded_unique
#print axioms code_value
#print axioms menu_decode
#print axioms image_decode
#print axioms image_menu
#print axioms reflect_decode
#print axioms capture_packet_menu
end PacketMenus
end InfinitaryCombinatorics.CountableSupport
