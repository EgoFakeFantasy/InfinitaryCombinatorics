import InfinitaryCombinatorics.InnerModel.Lists.Hulls.FirstSeed

/-! # Low returns from a critical tail

A point in the tail hull occurs at a least prefix even when the
background club varies. A limit prefix is impossible by completeness
of the club filter. At a last seed move just that seed into the new
background, shrinking the old background to a club of fixed points.
No elementary map on an arbitrary infinite sequence is required.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.Internal
universe u
variable {M : Structure.{u}}


/-- Moving one tail point into an arbitrary club suffices. The map
need only fix a club, the lower outputs, and the earlier seeds. -/
def MovingSeeds (k : M.Models KP) (X G F s p l N δ μ β : M.Domain) : Prop :=
  ∀ a, M.mem a μ → ¬ M.mem a δ → ∀ E, Oc_club_d μ E →
    ∃ j B, WindowMap k X G F s p X G F p l j ∧
      (∀ x, M.mem x β → Rd_entry_d x x j) ∧
      Oc_club_d μ B ∧ (∀ x, M.mem x B → Rd_entry_d x x j) ∧
      (∀ b, M.mem b a → ∀ z, Rd_entry_d b z N → Rd_entry_d z z j) ∧
      ∀ z, Rd_entry_d a z N → ∃ y, M.mem y E ∧ Rd_entry_d z y j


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

variable (move : MovingSeeds k X G F s p l N δ μ β)
include move

private theoremₛ remove_seed (xb : M.mem x β) (im : M.mem i μ)
    (ai : M.mem a i) (last : ∀ z, M.mem z i → ¬ M.mem a z) (ad : ¬ M.mem a δ)
    (h : AlwaysAt (M := M) X G F s p t N δ μ x i) :
    AlwaysAt (M := M) X G F s p t N δ μ x a := by
  intro E ce K v
  have om := reg.isCardinal.1
  haveₛ⟨j,B,m,low,cb,fix,prior,act⟩ := move a (om.transitive _ im _ ai) ad E ce
  haveₛ⟨L,cl,both⟩ := oc_inter_club_l I Z hw wm reg ce cb
  haveₛ⟨H,u⟩ := seed_exists Z data tl col (i := i) δ cl.1.1
  have xh := h L cl H u
  haveₛ⟨U,r,u⟩ := u
  haveₛ⟨V,q,v⟩ := v
  have um : M.MemberSubset U μ := fun z zu =>
    ((r z).mp zu).elim (cl.1.1 _) fun e => e.elim fun _ b => (col.bound_l b.2.2).2
  have vm : M.MemberSubset V μ := fun z zv =>
    ((q z).mp zv).elim (ce.1.1 _) fun e => e.elim fun _ b => (col.bound_l b.2.2).2
  apply m.forward Z (data.restrictSeeds Z um) (data.restrictSeeds Z vm) tl u v _ (low _ xb) xh
  intro z zu
  rcases (r z).mp zu with zl | ⟨b,bi,bd,bz⟩
  · haveₛ⟨ze,zb⟩ := (both z).mp zl
    exact ⟨z,(q z).mpr (.inl ze),fix _ zb⟩
  rcases (om.mem im).compare_eq_l Z.1 bi ai with eq | ba | ab
  · subst b
    haveₛ⟨y,ye,zy⟩ := act z bz
    exact ⟨y,(q y).mpr (.inl ye),zy⟩
  · exact ⟨z,(q z).mpr (.inr ⟨b,ba,bd,bz⟩),prior b ba z bz⟩
  · exact (last b bi ab).elim

theoremₛ MovingSeeds.low_return (od : M.IsOrdinal δ)
    (tail : ∀ y, M.mem y D ↔ ∃ a, ¬ M.mem a δ ∧ Rd_entry_d a y N)
    (u : WindowHull (M := M) X G F s D p t H) (xb : M.mem x β) (xh : M.mem x H) :
    Unavoidable (M := M) X G F s μ p t x := by
  haveₛ⟨i,im,h,prior⟩ := first_seed C reg data tl col tail u xh
  apply Classical.byContradiction
  intro bad
  have oi := reg.isCardinal.1.mem im
  have notsub (sub : M.MemberSubset i δ) : False := by
    apply bad
    intro E ce K v
    refine h E ce K ⟨E,?_,v⟩
    exact fun z => ⟨Or.inl,fun c => c.elim id fun ⟨a,ai,ad,_⟩ => (ad (sub a ai)).elim⟩
  have li : M.IsLimitOrdinal i := by
    refine ⟨oi,Classical.byContradiction fun no => notsub (fun z zi => (no ⟨z,zi⟩).elim),?_⟩
    intro a ai
    apply Classical.byContradiction
    intro no
    have last y yi ay := no ⟨y,yi,ay⟩
    have ad : ¬ M.mem a δ := by
      intro ad
      apply notsub
      intro b bi
      rcases oi.compare_eq_l Z.1 bi ai with eq | ba | ab
      · exact eq.symm ▸ ad
      · exact od.transitive _ ad _ ba
      · exact (last _ bi ab).elim
    exact prior a ai (remove_seed C hw wm reg data tl col move xb im ai last ad h)
  haveₛ⟨a,ai,e⟩ := h.earlier C hw wm reg data tl col im li
  exact prior a ai e

end InfinitaryCombinatorics.DoddJensen.Guessing
