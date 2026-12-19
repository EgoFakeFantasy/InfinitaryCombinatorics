import FineSmallHull

/-! # Transferring cofinality from a schedule to the singularized ordinal

For any cofinal set of instructions take the least fixed point just
before each one. The union of those hulls is closed under the entire
schedule. Its trace cannot be a proper initial segment of β. -/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Fine
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width

universe u
variable {M : Structure.{u}}
open InfinitaryCombinatorics.Jensen.Square
variable {ω U V B D W R s t r v X Y T j m n p q a b x y z w i k e f β d c u l α A C : M.Domain}

variable {Z : M.Models ZF}

set_predicate AtCut_d / atCut_m (B W s β p b e x) in M :=
  ⟪∃ r, Pred_d(W,s,e,r) ∧ First_d(B,r,β,p,b,x)⟫

set_predicate Before_d / before_m (U B W s β p b e Y) in M :=
  ⟪∃ r x, Pred_d(W,s,e,r) ∧ First_d(B,r,β,p,b,x) ∧ Hull_d(U,B,r,x,p,p,Y)⟫

theoremₛ Critical.atCut (H : Critical Z ω U B W s β p b) (es : M.mem e s) :
    ∃ x, AtCut_d B W s β p b e x := by
  obtain ⟨r,f⟩ := pred_ex Z W s e
  obtain ⟨x,g⟩ := first_ex Z H.bl.1 H.th.1.1 (H.prev _ (f.earlier H.ord es))
  exact ⟨x,r,f,g⟩

theoremₛ AtCut_d.unique (Z : M.Models ZF) (bo : M.IsOrdinal β)
    (v : AtCut_d B W s β p b e x) (w : AtCut_d B W s β p b e y) : x = y := by
  obtain ⟨r,f,g⟩ := v
  obtain ⟨t,k,l⟩ := w
  obtain rfl := Z.1.eq_of_same_members _ _ fun z => (f z).trans (k z).symm
  exact g.unique Z bo l

theoremₛ Before_d.mono (H : Critical Z ω U B W s β p b) (es : M.mem e s)
    (fs : M.mem f s) (h : Before_d U B W s β p b e X) (g : Before_d U B W s β p b f Y)
    (le : e = f ∨ Rd_entry_d e f W) : M.MemberSubset X Y := by
  obtain ⟨r,x,d,u,k⟩ := h
  obtain ⟨v,y,a,w,l⟩ := g
  have rv : M.MemberSubset r v := by
    intro z zr
    obtain ⟨zs,ze⟩ := (d z).mp zr
    exact (a z).mpr ⟨zs,le.elim (fun eq => eq ▸ ze) (H.ord.trans zs es fs ze)⟩
  exact k.below l rv (sub_comp (u.mono Z H.bl.1 w rv) l.2.1.1) l.2.1.2.1 l.2.1.2.1

theoremₛ Before_d.pre (h : Before_d U B W s β p b e X) (fe : Rd_entry_d f e W)
    (fs : M.mem f s) : ∀ m n, Rule_d f m n → M.MemberSubset m X → M.MemberSubset n X := by
  obtain ⟨_,_,d,_,k⟩ := h
  exact k.2.1.2.2.2.2 f ((d f).mpr ⟨fs,fe⟩)

theoremₛ Critical.cofinal_trace (H : Critical Z ω U B W s β p b)
    (as' : M.MemberSubset A s) (ne : ∃ e, M.mem e A)
    (cof : ∀ x, M.mem x s → ∃ e, M.mem e A ∧ Rd_entry_d x e W) :
    ∀ z, M.mem z β → ∃ e, M.mem e A ∧ ∃ x, AtCut_d B W s β p b e x ∧ M.mem z x := by
  obtainₛ P, pow := ⟪𝒫(U)⟫
  obtainₛ D, read := ⟪Y ∈ P | ∃ e ∈ A, Before_d(U,B,W,s,β,p,b,e,Y)⟫
  have get e (ea : M.mem e A) : ∃ Y, M.mem Y D ∧ Before_d U B W s β p b e Y := by
    obtain ⟨x,r,k,f⟩ := H.atCut (as' e ea)
    obtain ⟨Y,g⟩ := (H.toBasis.cut (k.earlier H.ord (as' e ea)).1.1).hull (H.iu f.1) H.pu H.pu
    exact ⟨Y,(read Y).mpr ⟨(pow _).mpr g.1,e,ea,r,x,k,f,g⟩,r,x,k,f,g⟩
  obtain ⟨f,fa⟩ := ne
  obtain ⟨V,vd,_,_,_,fst,v⟩ := get f fa
  have dir : Directed_d D := by
    refine ⟨⟨V,vd⟩,?_⟩
    intro Y yd T td
    obtain ⟨_,e,ea,h⟩ := (read Y).mp yd
    obtain ⟨_,l,la,g⟩ := (read T).mp td
    have es := as' _ ea
    have ls := as' _ la
    rcases H.ord.cmp es ls with eq|el|le
    · exact ⟨T,td,h.mono H es ls g (Or.inl eq),sub_id _⟩
    · exact ⟨T,td,h.mono H es ls g (Or.inr el),sub_id _⟩
    · exact ⟨Y,yd,sub_id _,g.mono H ls es h (Or.inr le)⟩
  have en : Enforced D s := by
    intro z zs Y yd
    obtain ⟨_,e,ea,h⟩ := (read Y).mp yd
    obtain ⟨l,la,zl⟩ := cof z zs
    obtain ⟨T,td,g⟩ := get l la
    have es := as' _ ea
    have ls := as' _ la
    rcases H.ord.cmp es ls with eq|el|le
    · exact ⟨T,td,h.mono H es ls g (Or.inl eq),g.pre zl zs⟩
    · exact ⟨T,td,h.mono H es ls g (Or.inr el),g.pre zl zs⟩
    · exact ⟨Y,yd,sub_id _,h.pre (H.ord.trans zs ls es zl le) zs⟩
  obtainₛ X, u := ⟪⋃D⟫
  obtainₛ c, cut := ⟪z ∈ β | z ∈ X⟫
  have cb : M.MemberSubset c β := fun z zc => ((cut _).mp zc).1
  have into z (zc : M.mem z c) : ∃ e, M.mem e A ∧ ∃ x, AtCut_d B W s β p b e x ∧
      M.mem z x ∧ M.MemberSubset x c := by
    obtain ⟨zb,zx⟩ := (cut z).mp zc
    obtain ⟨Y,yd,zy⟩ := (u z).mp zx
    obtain ⟨_,e,ea,r,x,d,f',g⟩ := (read Y).mp yd
    exact ⟨e,ea,x,⟨r,d,f'⟩,g.fix_iff.mp f'.2.2.1 z zb zy,fun y yx =>
      (cut y).mpr ⟨H.bl.1.transitive _ f'.1 _ yx,(u _).mpr ⟨Y,yd,g.2.1.1 _ yx⟩⟩⟩
  have co : M.IsOrdinal c := by
    apply H.bl.1.of_transitive_subset cb
    intro z zc y yz
    obtain ⟨_,_,_,⟨_,_,g⟩,zx,xc⟩ := into z zc
    exact xc _ ((H.bl.1.mem g.1).transitive _ zx _ yz)
  have bc : M.MemberSubset b c := fun y yb => (cut _).mpr
    ⟨H.bl.1.transitive _ H.th.1.1 _ yb,(u _).mpr ⟨V,vd,v.2.1.1 _ (fst.2.1 _ yb)⟩⟩
  have px : M.MemberSubset p X := fun y yp => (u _).mpr ⟨V,vd,v.2.1.2.1 _ yp⟩
  have fix : Fix_d B s β p c := by
    refine ⟨X,⟨fun z zc => ((cut z).mp zc).2,px,px,directed_shut Z H.hw dir u H.base
      (enforced_of_all ?_),directed_shut Z H.hw dir u H.top en⟩,
      fun z zb zx => (cut z).mpr ⟨zb,zx⟩⟩
    intro Y yd
    obtain ⟨_,_,_,_,_,_,_,g⟩ := (read Y).mp yd
    exact g.2.1.2.2.2.1
  have le := sub_of_not_lt Z H.bl.1 co (fun lt => H.th.1.2 c lt bc fix)
  intro z zb
  obtain ⟨e,ea,x,g,zx,_⟩ := into z (le _ zb)
  exact ⟨e,ea,x,g,zx⟩

end InfinitaryCombinatorics.Jensen.Fine
