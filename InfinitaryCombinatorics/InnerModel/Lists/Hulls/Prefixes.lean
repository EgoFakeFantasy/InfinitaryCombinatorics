import InfinitaryCombinatorics.InnerModel.Lists.Hulls.Size

/-! # Packing finite prefixes of a countable set of parameters

Only the injection into omega is external to the level. For each
internal natural number a single parameter of the level suffices to
recover all the entries below it.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.Internal
universe u
variable {M : Structure.{u}}


section
variable (e : Extensional M)

set_predicate PlainFill / plainFill_m (X G s β) in M using e :=
  ⟪∃ p ∈ X, ∀ U, Ra_tclosed_d(X,G,U) → s ⊆ U → p ∈ U → β ⊆ U⟫

set_predicate PrefixSeeds / prefixSeeds_m (D f n U) in M :=
  ⟪∀ x ∈ D, ∀ i ∈ n, rd_entry0_sat_l(x,i,f) → x ∈ U⟫

set_predicate PrefixRead / prefixRead_m (X G s D f n x) in M using e :=
  ⟪∀ U, Ra_tclosed_d(X,G,U) → s ⊆ U → PrefixSeeds(D,f,n,U) → x ∈ U⟫

set_predicate PacksPrefix / packsPrefix_m (X D f n) in M using e :=
  ⟪∃ p ∈ X, ∀ U, rd_closed_sat_l(U) → p ∈ U → PrefixSeeds(D,f,n,U)⟫

end

variable {X F G s D p q i j U V H K A B z : M.Domain}
variable {w χ μ β N δ t a b c r d Y T R W E ξ l x y : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K₀" => ZF.models_kpi_l Z

variable {f ν n m : M.Domain}

theoremₛ pack_prefix (hw : M.IsOmega w) (cl : Rd_closed_d X) (px : M.mem p X)
    (dx : M.MemberSubset D X) (inj : M.IsSetInjectionFromTo I f D w)
    (nw : M.mem n w) : PacksPrefix (M := M) X D f n := by
  apply hw.induction (fun a => PacksPrefix (M := M) X D f a) ?_ ?_ ?_ n nw
  · obtainₛ E,read := ⟪i ∈ w | PacksPrefix(X,D,f,i)⟫
    exact ⟨E,read⟩
  · intro e empty
    exact ⟨p,px,fun _ _ _ _ _ i hi => (empty i hi).elim⟩
  intro i _ ih j succ
  haveₛ⟨q,qx,r⟩ := ih
  by_cases h : ∃ y, M.mem y D ∧ Rd_entry_d y i f
  · haveₛ⟨y,yd,yi⟩ := h
    haveₛ⟨a,ax,tag⟩ := cl.pair_l k qx (dx _ yd)
    refine ⟨a,ax,?_⟩
    intro U c au x xd t tj xt
    obtain ⟨qu,yu⟩ := c.unpair_l k au tag
    rcases (succ t).mp tj with ti | eq
    · exact r U c qu x xd t ti xt
    obtain rfl := Z.1.eq_of_same_members _ _ eq
    exact (inj.2 x y _ xt yi).symm ▸ yu
  refine ⟨q,qx,?_⟩
  intro U c qu x xd t tj xt
  rcases (succ t).mp tj with ti | eq
  · exact r U c qu x xd t ti xt
  obtain rfl := Z.1.eq_of_same_members _ _ eq
  exact (h ⟨x,xd,xt⟩).elim

theoremₛ PrefixRead.mono (r : PrefixRead (M := M) X G s D f n x)
    (nm : M.MemberSubset n m) : PrefixRead (M := M) X G s D f m x :=
  fun U cl su q => r U cl su (fun _ yd _ hi => q _ yd _ (nm _ hi))

include Z in
theoremₛ prefixes_cover (hw : M.IsOmega w) (full : Ra_tclosed_d X G X) (tr : M.MemberSubset s X)
    (dx : M.MemberSubset D X) (inj : M.IsSetInjectionFromTo I f D w)
    (generate : ∀ U, Ra_tclosed_d X G U → M.MemberSubset s U → M.MemberSubset D U → M.MemberSubset β U)
    (xb : M.mem x β) : ∃ n, M.mem n w ∧ PrefixRead (M := M) X G s D f n x := by
  obtainₛ E,read := ⟪x ∈ X | ∃ n ∈ w, PrefixRead(X,G,s,D,f,n,x)⟫
  haveₛ⟨e,_,ew⟩ := hw.1.1
  have se : M.MemberSubset s E := fun _ h => (read _).mpr ⟨tr _ h,e,ew,fun _ _ su _ => su _ h⟩
  have de : M.MemberSubset D E := by
    intro y yd
    haveₛ⟨i,iw,yi⟩ := inj.1.2.2 _ yd
    haveₛ⟨m,mi,mw⟩ := hw.1.2 i iw
    exact (read _).mpr ⟨dx _ yd,m,mw,fun _ _ _ q => q _ yd _ mi.predecessor_mem yi⟩
  have up {a b} (aw : M.mem a w) (bw : M.mem b w) :
      ∃ i, M.mem i w ∧ M.MemberSubset a i ∧ M.MemberSubset b i := by
    have ow := hw.isOrdinal k
    rcases ow.compare_eq_l Z.1 aw bw with eq | lt | gt
    · subst b; exact ⟨a,aw,fun _ h => h,fun _ h => h⟩
    · exact ⟨b,bw,(ow.mem bw).transitive _ lt,fun _ h => h⟩
    · exact ⟨a,aw,fun _ h => h,(ow.mem aw).transitive _ gt⟩
  have closed : Ra_tclosed_d X G E := by
    refine ⟨fun _ h => ((read _).mp h).1,?_,?_⟩
    · intro o a b c ae be ce y ev
      haveₛ⟨_,_,aw,u⟩ := (read _).mp ae
      haveₛ⟨_,_,bw,v⟩ := (read _).mp be
      haveₛ⟨_,_,cw,t⟩ := (read _).mp ce
      haveₛ⟨_,iw,ai,bi⟩ := up aw bw
      haveₛ⟨n,nw,in',cn⟩ := up iw cw
      have atAll : PrefixRead (M := M) X G s D f n y := fun U cl su r =>
        cl.2.1 o a b c (((u.mono ai).mono in') U cl su r) (((v.mono bi).mono in') U cl su r)
          (t.mono cn U cl su r) y ev
      exact (read _).mpr ⟨atAll X full tr (fun _ h _ _ _ => dx _ h),n,nw,atAll⟩
    · intro a ae y ay
      haveₛ⟨_,n,nw,r⟩ := (read _).mp ae
      exact (read _).mpr ⟨full.2.2 _ ((read _).mp ae).1 _ ay,n,nw,fun U c su t => c.2.2 _ (r _ c su t) _ ay⟩
  exact ((read x).mp (generate E closed se de _ xb)).2

end InfinitaryCombinatorics.DoddJensen.Guessing
