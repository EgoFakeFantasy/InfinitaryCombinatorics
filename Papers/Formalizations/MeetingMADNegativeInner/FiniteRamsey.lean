import Formalizations.MeetingMADNegativeInner.SelectiveDiagonal
import Formalizations.MeetingMADNegativeInner.RichRow

/-! Selective ultrafilters have the actual finite-arity Ramsey property in an
arbitrary model of ZFC. The induction takes place on that model's own omega
using one displayed definable predicate, including nonstandard arities. -/
namespace Formalizations.MeetingMADNegativeInner
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport

universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

variable (M : Structure.{u}) in
set_predicate SliceColor_d / sliceColor_m (C x p) in M :=
  ⟪∃ q ∈ C, ∀ y, y ∈ q ↔ y ∈ p ∨ y=x⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate AllSlice_d / allSlice_m (n C x V) in M using I :=
  ⟪∀ p, p ⊆ V → Formula.satisfies_equinumerous_iff(n,p) → SliceColor_d(C,x,p)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate HomSlice_d / homSlice_m (n C x V) in M using I :=
  ⟪AllSlice_d(n,C,x,V) ∨
    ∀ p, p ⊆ V → Formula.satisfies_equinumerous_iff(n,p) →
      ¬ sliceColor_sat_l(C,x,p)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate FiniteRamseyAt_d / finiteRamseyAt_m (U n) in M using I :=
  ⟪∀ Y ∈ U, ∀ C, ∃ V ∈ U, V ⊆ Y ∧
    ((∀ p, p ⊆ V → Formula.satisfies_equinumerous_iff(n,p) → p ∈ C) ∨
      (∀ p, p ⊆ V → Formula.satisfies_equinumerous_iff(n,p) → p ∉ C))⟫

variable {w U : M.Domain}

/-- One actual successor-arity step. The earlier arity is used only to
select each slice, and pair selectivity gives the required diagonal. -/
theoremₛ finite_ramsey_step (hw : M.IsOmega w)
    (uf : FilterZF.Maximal_d (ℳ := M) w U)
    (free : ∀ V, M.mem V U → ¬ Finite_d pairs w V)
    (select : ∀ R, ∃ H, M.mem H U ∧ HomPair_d M R H)
    {n s} (hn : M.mem n w) (hs : M.SuccessorOf s n)
    (hsw : M.mem s w) (ih : FiniteRamseyAt_d pairs U n) :
    FiniteRamseyAt_d pairs U s := by
  intro Y hY C
  obtain_dep ⟨P,power⟩ := ZF.exists_powerSet zf w
  let ρ := ((Definable.nilEnv n).push n).push C
  let φ : BinarySchema 2 := {
    code := closedₛ homSlice_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have read x V : φ.denote ρ x V ↔ HomSlice_d pairs n C x V :=
    readₛ homSlice_sat_l pairs Z.1 ((ρ.push x).push V) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨F,fn,choose⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := w) (Y := U) (by
    intro x hx
    obtainₛ D,law := ⟪p ∈ P | SliceColor_d(C,x,p)⟫
    obtain_dep ⟨V,hV,_,hom⟩ := ih w uf.1.2.1 D
    refine ⟨V,hV,(read x V).mpr ?_⟩
    rcases hom with yes | no
    · exact Or.inl (fun p hp he => ((law p).mp (yes p hp he)).2)
    · refine Or.inr (fun p hp he hit => no p hp he ?_)
      exact (law p).mpr ⟨(power p).mpr (fun y hy => uf.1.1 V hV y (hp y hy)),hit⟩)
  obtain_dep ⟨H,hH,diag⟩ := selective_diagonal Z hw uf free select fn
  obtainₛ B,blaw := ⟪x ∈ w | ∃ V, entry_sat_l(x,V,F) ∧ AllSlice_d(n,C,x,V)⟫ using pairs
  obtainₛ D,dlaw := ⟪x ∈ w | x ∉ B⟫
  obtain_dep ⟨K,hK,kH,kY⟩ := uf.1.2.2.2 H Y hH hY
  have ord := hw.isOrdinal kp
  have unpack (V : M.Domain) (vH : M.MemberSubset V H)
      (q : M.Domain) (qV : M.MemberSubset q V) (size : M.Equinumerous pairs s q) :
      ∃ x, M.mem x V ∧ ∃ p T, Entry_d M x T F ∧ M.MemberSubset p T ∧
        M.Equinumerous pairs n p ∧ (SliceColor_d M C x p ↔ M.mem q C) := by
    obtain_dep ⟨g,hg⟩ := size
    obtain_dep ⟨z,hz,nz⟩ := hg.1.1.2.2 n hs.predecessor_mem
    obtain_dep ⟨x,hx,min⟩ := KP.mem_minimal_exists_d kp ⟨z,hz⟩
    have xv := qV x hx
    have xH := vH x xv
    have xw := uf.1.1 H hH x xH
    obtain_dep ⟨p,erase⟩ := ZF.erase_set_l zf x q
    have es := erase_successor_size Z hw hn hs hsw ⟨g,hg⟩ hx erase
    obtain_dep ⟨T,_,xT⟩ := fn.2.2 x xw
    have pt : M.MemberSubset p T := by
      intro y hy
      obtain_dep ⟨yq,ne⟩ := (erase y).mp hy
      have yH := vH y (qV y yq)
      have yw := uf.1.1 H hH y yH
      rcases ord.compare_eq_l Z.1 yw xw with same | yx | xy
      · exact (ne same).elim
      · exact (min y yq yx).elim
      · exact diag x xH y yH xy T xT
    have ins : ∀ y, M.mem y q ↔ M.mem y p ∨ y=x := by
      intro y
      constructor
      · intro hy
        by_cases e : y=x
        · exact Or.inr e
        · exact Or.inl ((erase y).mpr ⟨hy,e⟩)
      · rintro (hy | rfl)
        · exact ((erase y).mp hy).1
        · exact hx
    have ins' (y : M.Domain) : M.mem y q ↔ M.mem y p ∨
        ∀ a, M.mem a y ↔ M.mem a x :=
      (ins y).trans (or_congr Iff.rfl ⟨fun e => e ▸ fun _ => Iff.rfl,
        Z.1.eq_of_same_members y x⟩)
    refine ⟨x,xv,p,T,xT,pt,es,?_⟩
    constructor
    · rintro ⟨q',hq',eq⟩
      exact (Z.1.eq_of_same_members q' q (fun y => (eq y).trans (ins' y).symm)) ▸ hq'
    · exact fun hq => ⟨q,hq,ins'⟩
  rcases FilterZF.maximal_decides_d kp power uf
      (fun x hx => ((blaw x).mp hx).1) dlaw with bU | dU
  · obtain_dep ⟨V,hV,vK,vB⟩ := uf.1.2.2.2 K B hK bU
    refine ⟨V,hV,fun x hx => kY x (vK x hx),Or.inl ?_⟩
    intro q qV size
    obtain_dep ⟨x,xv,p,T,xT,pt,es,e⟩ := unpack V (fun y hy => kH y (vK y hy)) q qV size
    obtain_dep ⟨T',xT',good⟩ := ((blaw x).mp (vB x xv)).2
    have same := fn.1.2 x T' T xT' xT
    exact e.mp ((same ▸ good) p pt es)
  · obtain_dep ⟨V,hV,vK,vD⟩ := uf.1.2.2.2 K D hK dU
    refine ⟨V,hV,fun x hx => kY x (vK x hx),Or.inr ?_⟩
    intro q qV size hit
    obtain_dep ⟨x,xv,p,T,xT,pt,es,e⟩ := unpack V (fun y hy => kH y (vK y hy)) q qV size
    rcases (read x T).mp (choose x T xT) with yes | no
    · exact ((dlaw x).mp (vD x xv)).2 ((blaw x).mpr
        ⟨((dlaw x).mp (vD x xv)).1,T,xT,yes⟩)
    · exact no p pt es (e.mpr hit)

/-- Internal natural-number induction gives binary Ramsey at every
internally finite ordinal arity. -/
theoremₛ finite_ramsey_all_ordinals (hw : M.IsOmega w)
    (uf : FilterZF.Maximal_d (ℳ := M) w U)
    (free : ∀ V, M.mem V U → ¬ Finite_d pairs w V)
    (select : ∀ R, ∃ H, M.mem H U ∧ HomPair_d M R H) :
    ∀ n, M.mem n w → FiniteRamseyAt_d pairs U n := by
  apply hw.induction (fun n => FiniteRamseyAt_d pairs U n)
  · obtainₛ D,law := ⟪n ∈ w | FiniteRamseyAt_d(U,n)⟫ using pairs
    exact ⟨D,law⟩
  · intro o ho Y hY C
    have empty_eq p (he : M.Equinumerous pairs o p) : p=o := by
      obtain_dep ⟨f,hf⟩ := he.symm zf pairs
      apply Z.1.eq_of_same_members p o
      intro x
      constructor
      · intro hx
        obtain_dep ⟨y,hy,_⟩ := hf.1.1.2.2 x hx
        exact (ho y hy).elim
      · exact fun hx => (ho x hx).elim
    refine ⟨Y,hY,fun x hx => hx,?_⟩
    by_cases h : M.mem o C
    · exact Or.inl (fun p _ he => (empty_eq p he).symm ▸ h)
    · exact Or.inr (fun p _ he hp => h (empty_eq p he ▸ hp))
  · intro n hn ih s hs
    have hsw : M.mem s w := by
      obtain_dep ⟨t,ht,htw⟩ := hw.1.2 n hn
      exact (Z.1.eq_of_same_members s t (fun x => (hs x).trans (ht x).symm)).symm ▸ htw
    exact finite_ramsey_step Z hw uf free select hn hs hsw ih

/-- The exact arbitrary finite raw-packet receiver used by the model-internal
rich packet forcing. It accepts all actual internally finite sets, not just
external arity parameters. -/
theoremₛ raw_hom_finite_of_selective (hw : M.IsOmega w)
    (uf : FilterZF.Maximal_d (ℳ := M) w U)
    (free : ∀ V, M.mem V U → ¬ Finite_d pairs w V)
    (select : ∀ R, ∃ H, M.mem H U ∧ HomPair_d M R H) :
    RawHomFinite_d pairs w U := by
  intro T fin Y hY C
  obtain_dep ⟨n,hn,eq⟩ := finite_ordinal_rep Z hw fin
  obtain_dep ⟨V,hV,sub,hom⟩ := finite_ramsey_all_ordinals Z hw uf free select n hn Y hY C
  refine ⟨V,hV,sub,?_⟩
  rcases hom with yes | no
  · exact Or.inl (fun p hp he => yes p hp (eq.trans zf pairs he))
  · exact Or.inr (fun p hp he => no p hp (eq.trans zf pairs he))

#print axioms finite_ramsey_step
#print axioms finite_ramsey_all_ordinals
#print axioms raw_hom_finite_of_selective
end Formalizations.MeetingMADNegativeInner
