import InfinitaryCombinatorics.InnerModel.Lists.Hulls.Seeds

/-! # A first unavoidable prefix cannot be a nonzero limit

For each earlier prefix choose a club omitting the point. Their
intersection is a club since the prefix is shorter than μ. Continuity
then contradicts unavoidability at the limit. The first bound below μ
comes separately, using the empty background.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.Internal
universe u
variable {M : Structure.{u}}


variable (e : M.Models KP) in
private set_predicate AvoidAt / avoidAt_m (X G F s p t N δ μ x i E) in M using e,e.1 :=
  ⟪Oc_club_d(μ,E) ∧ ∃ H, SeedHull(X,G,F,s,p,t,N,δ,E,i,H) ∧ x ∉ H⟫


variable {X F G s D p q i j U V H K A B z : M.Domain}
variable {w χ μ β N δ t a b c r d Y T R W E ξ l x y : M.Domain}
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K₀" => ZF.models_kpi_l Z

variable (hw : M.IsOmega w) (wm : M.mem w μ) (reg : M.IsRegularCardinal I μ)
    (data : WindowData k X G F s μ p l) (tl : M.MemberSubset t l) (col : Fn0_d μ μ N)
include hw wm reg data tl col

theoremₛ AlwaysAt.earlier (im : M.mem i μ) (li : M.IsLimitOrdinal i)
    (h : AlwaysAt (M := M) X G F s p t N δ μ x i) :
    ∃ a, M.mem a i ∧ AlwaysAt (M := M) X G F s p t N δ μ x a := by
  apply Classical.byContradiction
  intro bad
  let φ : BinarySchema 10 := ⟨closedₛ avoidAt_m (.bound 11) (.bound 10) (.bound 9) (.bound 8)
    (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest⟩
  let ρ := (⟨fun _ => X,fun _ => X⟩ : Env M 1).push G |>.push F |>.push s |>.push p |>.push t
    |>.push N |>.push δ |>.push μ |>.push x
  have sat a E : φ.denote ρ a E ↔ AvoidAt (M := M) X G F s p t N δ μ x a E :=
    readₛ avoidAt_sat_l k ..
  haveₛ⟨P,L,fn,pick⟩ := ZFC.collect_choice_l I C φ ρ i (by
    intro a ai
    apply Classical.byContradiction
    intro no
    exact bad ⟨a,ai,fun E ce H u => Classical.byContradiction fun miss =>
      no ⟨E,(sat a E).mpr ⟨ce,H,u,miss⟩⟩⟩)
  haveₛ⟨E,ce,read⟩ := oc_small_inter_club_l I Z hw wm reg im (fn0_of_function_l k fn)
    fun a D ad => ((sat a D).mp (pick a D ad)).1
  haveₛ⟨H,u⟩ := seed_exists Z data tl col (i := i) δ ce.1.1
  haveₛ⟨a,ai,K,v,xk⟩ := u.continuous Z data tl col ce.1.1 li (h E ce H u)
  haveₛ⟨D,_,ad⟩ := fn.2.2 a ai
  haveₛ⟨_,U,q,no⟩ := (sat a D).mp (pick a D ad)
  exact no (v.mono q (fun z ze => ((read z).mp ze).2 a D ad) (fun _ e => e) x xk)

omit wm hw in
theoremₛ first_seed
    (tail : ∀ y, M.mem y D ↔ ∃ a, ¬ M.mem a δ ∧ Rd_entry_d a y N)
    (u : WindowHull (M := M) X G F s D p t H) (xh : M.mem x H) :
    ∃ i, M.mem i μ ∧ AlwaysAt (M := M) X G F s p t N δ μ x i ∧
      ∀ a, M.mem a i → ¬ AlwaysAt (M := M) X G F s p t N δ μ x a := by
  obtainₛ O,empty := ⟪∅[M]⟫
  have start : SeedHull (M := M) X G F s p t N δ O μ H := by
    refine ⟨D,fun y => (tail y).trans ?_,u⟩
    constructor
    · rintro ⟨a,ad,ay⟩
      exact .inr ⟨a,(col.bound_l ay).1,ad,ay⟩
    · rintro (e | ⟨a,_,ad,ay⟩)
      · exact (empty _ e).elim
      · exact ⟨a,ad,ay⟩
  haveₛ⟨a,am,K,v,xk⟩ := start.continuous Z data tl col (fun z zo => (empty z zo).elim)
    reg.isLimitOrdinal xh
  have hit : AlwaysAt (M := M) X G F s p t N δ μ x a :=
    fun _ _ _ h => v.mono h (fun z zo => (empty z zo).elim) (fun _ e => e) _ xk
  obtainₛ B,read := ⟪i ∈ μ | AlwaysAt(X,G,F,s,p,t,N,δ,μ,x,i)⟫
  haveₛ⟨i,ib,least⟩ := KP.mem_minimal_exists_d k ⟨a,(read _).mpr ⟨am,hit⟩⟩
  haveₛ⟨im,r⟩ := (read i).mp ib
  exact ⟨i,im,r,fun z zi h => least z ((read z).mpr
    ⟨reg.isCardinal.1.transitive _ im _ zi,h⟩) zi⟩

end InfinitaryCombinatorics.DoddJensen.Guessing
