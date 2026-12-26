import InfinitaryCombinatorics.InnerModel.Guessing.Parts

/-! # From failure of G to a stationary almost disjoint ladder system

Choose one missed ladder at every bad point of a sequence enumerating
the countably infinite subsets of μ. Restrict to the club closed under
codes of all countably infinite parts of earlier ladders. Any infinite
overlap would then give a strictly earlier hit on the later ladder.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}
open YesMetaZFC.SetTheory.Ideal
section
variable (I : kpair_convention_l.Interpretation M)

set_predicate Avoids / avoids_m (w ν D γ X) in M using I :=
  ⟪Formula.satisfies_isCofinality_iff(ν,γ) ∧ Test(ν,γ,X) ∧ ¬ PriorHit(w,D,γ,X)⟫

set_predicate TraceParts / traceParts_m (w A γ P) in M using I :=
  ⟪∃ X, Formula.satisfies_orderedPairMem_iff(γ,X,A) ∧ Parts(w,X,P)⟫

end

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable {w μ ν D A S X Y : M.Domain}

theoremₛ missed_ladders (bad : ¬ ObjectG I w ν μ) (seq : Sequence I w μ D) :
    ∃ S A R, Oc_stationary_d μ S ∧ M.IsSetFunctionFromTo I A S R ∧
      ∀ γ X, M.PairMember I γ X A → Avoids I w ν D γ X := by
  obtainₛ S, cut := ⟪γ ∈ μ | ∃ X, Avoids(w,ν,D,γ,X)⟫ via Z using I
  have station : Oc_stationary_d μ S := by
    refine ⟨fun γ m => ((cut γ).mp m).1,?_⟩
    intro E club
    apply Classical.byContradiction
    intro no
    apply bad
    refine ⟨D,E,seq,club,?_⟩
    intro γ ge cof X test
    apply Classical.byContradiction
    intro miss
    exact no ⟨γ,(cut γ).mpr ⟨club.1.1 γ ge,X,cof,test,miss⟩,ge⟩
  let φ : BinarySchema 3 :=
    ⟨closedₛ avoids_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest⟩
  let env : Env M 3 := ⟨Fin.cases w (Fin.cases ν (fun _ => D)),fun _ => w⟩
  have read γ X : φ.denote env γ X ↔ Avoids I w ν D γ X := readₛ avoids_sat_l I Z.1 ..
  obtain_dep ⟨R,A,fn,miss⟩ := choose_graph C φ env read (fun γ m => ((cut γ).mp m).2)
  exact ⟨S,A,R,station,fn,miss⟩

theoremₛ thin_of_no_piece (hw : M.IsOmega w)
    (no : ∀ T, M.MemberSubset T X → M.MemberSubset T Y → M.Equinumerous I T w → False) :
    Thin I w X Y := by
  obtainₛ B, cut := ⟪x ∈ X | x ∈ Y⟫ via Z
  refine ⟨B,cut,(below_iff_not_le C (ZF.omega_cardinal_l I Z hw)).mpr ?_⟩
  intro le
  obtain_dep ⟨T,tb,eq⟩ := exact_piece C le
  exact no T (fun x h => ((cut x).mp (tb x h)).1) (fun x h => ((cut x).mp (tb x h)).2) eq

theoremₛ early_parts_club {R U c G : M.Domain}
    (hw : M.IsOmega w) (wm : M.mem w μ) (reg : M.IsRegularCardinal I μ)
    (space : M.IsFunctionSpace I G w ν) (small : Below I G μ)
    (sm : M.MemberSubset S μ) (fn : M.IsSetFunctionFromTo I A S R)
    (miss : ∀ γ X, M.PairMember I γ X A → Avoids I w ν D γ X)
    (parts : Parts I w μ U) (inj : M.IsSetInjectionFromTo I c U μ)
    (decode : ∀ T i, M.PairMember I T i c → Counted I w μ T → M.PairMember I i T D) :
    ∃ B, Oc_club_d μ B ∧ ∀ δ, M.mem δ B → ∀ γ X, M.mem γ δ →
      M.PairMember I γ X A → ∀ T, Counted I w X T →
        ∃ i, M.mem i δ ∧ M.PairMember I i T D := by
  let φ : BinarySchema 2 := ⟨closedₛ traceParts_m (.bound 2) (.bound 3) (.bound 1) .newest⟩
  let env : Env M 2 := ⟨Fin.cases w (fun _ => A),fun _ => w⟩
  have read γ P : φ.denote env γ P ↔ TraceParts I w A γ P := readₛ traceParts_sat_l I Z.1 ..
  obtain_dep ⟨_,F,ff,trace⟩ := choose_graph C φ env read (X := S) (by
    intro γ gs
    obtain_dep ⟨X,_,gx⟩ := fn.2.2 γ gs
    obtain_dep ⟨P,hp⟩ := parts_exist C w X
    exact ⟨P,X,gx,hp⟩)
  have size γ P (gp : M.PairMember I γ P F) : Below I P μ := by
    obtain_dep ⟨X,gx,hp⟩ := trace γ P gp
    obtain_dep ⟨r,rank⟩ := (miss γ X gx).2.1.2.2
    obtain_dep ⟨a,am,ga⟩ := small
    exact ⟨a,am,transLE C (parts_le C hp ⟨r,rank.2.1.1⟩ space) ga⟩
  have covered γ P (gp : M.PairMember I γ P F) : M.MemberSubset P U := by
    obtain_dep ⟨X,gx,hp⟩ := trace γ P gp
    intro T tp
    obtain ⟨tx,eq⟩ := (hp T).mp tp
    have gm := sm γ (fn.input_mem_of_pairMember gx)
    exact (parts T).mpr ⟨fun x m => reg.isCardinal.1.transitive γ gm x
      ((miss γ X gx).2.1.1 x (tx x m)),eq⟩
  obtain_dep ⟨B,club,close⟩ := code_club C hw wm reg ff size covered inj
  refine ⟨B,club,?_⟩
  intro δ db γ X gd gx T count
  obtain_dep ⟨P,_,gp⟩ := ff.2.2 γ (fn.input_mem_of_pairMember gx)
  obtain_dep ⟨Y,gy,hp⟩ := trace γ P gp
  have tp := (hp T).mpr ((fn.1.2 γ X Y gx gy) ▸ count)
  have tu := covered γ P gp T tp
  obtain_dep ⟨i,_,ti⟩ := inj.1.2.2 T tu
  exact ⟨i,close δ db γ P gd gp T tp i ti,decode T i ti ((parts T).mp tu)⟩

theoremₛ ladders_of_not_g (hw : M.IsOmega w) (wm : M.mem w μ)
    (reg : M.IsRegularCardinal I μ) (powers : CountablePowers I w ν μ)
    (bad : ¬ ObjectG I w ν μ) : ObjectLadders I w ν μ := by
  obtain_dep ⟨F,G,space,target,eq,small⟩ := powers
  obtain_dep ⟨U,parts⟩ := parts_exist C w μ
  obtain_dep ⟨c,inj⟩ := transLE C (parts_bound C parts space) (equi_le C eq)
  obtain_dep ⟨D,seq,decode⟩ := decode_sequence C reg.isCardinal.1 wm inj
  obtain_dep ⟨S,A,R,station,fn,miss⟩ := missed_ladders C bad seq
  obtain_dep ⟨B,club,early⟩ := early_parts_club C hw wm reg target small station.1
    fn miss parts inj decode
  obtainₛ S', cut := ⟪γ ∈ S | γ ∈ B⟫ via Z
  have sub : M.MemberSubset S' S := fun γ m => ((cut γ).mp m).1
  have st : Oc_stationary_d μ S' := by
    refine ⟨fun γ m => station.1 γ (sub γ m),?_⟩
    intro E cl
    obtain_dep ⟨K,ck,cap⟩ := oc_inter_club_l I Z hw wm reg club cl
    obtain_dep ⟨γ,gs,gk⟩ := station.2 K ck
    obtain ⟨gb,ge⟩ := (cap γ).mp gk
    exact ⟨γ,(cut γ).mpr ⟨gs,gb⟩,ge⟩
  obtainₛ p, part := ⟪A ↾ S'⟫ using I via Z
  have avoid γ X δ Y (gx : M.PairMember I γ X A) (dy : M.PairMember I δ Y A)
      (db : M.mem δ B) (gd : M.mem γ δ) T (tx : M.MemberSubset T X)
      (ty : M.MemberSubset T Y) (tw : M.Equinumerous I T w) : False := by
    obtain_dep ⟨i,id',it⟩ := early δ db γ X gd gx T ⟨tx,tw⟩
    exact (miss δ Y dy).2.2 ⟨i,id',T,it,T,fun x =>
      ⟨fun h => ⟨h,ty x h⟩,fun h => h.1⟩,tw⟩
  refine ⟨S',p,st,⟨R,part.isSetFunctionFromTo fn sub⟩,?_,?_⟩
  · intro γ X h
    have a := miss γ X ((part.2 γ X).mp h).2
    exact ⟨a.1,a.2.1⟩
  intro γ X δ Y h g ne
  obtain ⟨gs,gx⟩ := (part.2 γ X).mp h
  obtain ⟨ds,dy⟩ := (part.2 δ Y).mp g
  apply thin_of_no_piece C hw
  intro T tx ty tw
  rcases reg.isCardinal.1.compare_eq_l Z.1 (st.1 γ gs) (st.1 δ ds) with e | gd | dg
  · exact ne e
  · exact avoid γ X δ Y gx dy ((cut δ).mp ds).2 gd T tx ty tw
  exact avoid δ Y γ X dy gx ((cut γ).mp gs).2 dg T ty tx tw

end InfinitaryCombinatorics.DoddJensen.Guessing
