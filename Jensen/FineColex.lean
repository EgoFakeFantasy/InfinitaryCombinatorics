import FineTrace

/-! # The canonical order of finite parameters

Compare finite subsets of a well-ordered carrier at the largest point
of disagreement. Transfer the upstream theorem on finite ordinal
parameters along the collapse of the carrier order. -/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Fine
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width

universe u
variable {M : Structure.{u}}
open InfinitaryCombinatorics.Jensen.Square
variable {ω U V B D W R s t r v X Y T j m n p q a b x y z w i k e f β d c u l α A C : M.Domain}

set_predicate Less_d / less_m (W p q) in M :=
  ⟪∃ b ∈ q, b ∉ p ∧ ∀ a ∈ p, a ∉ q → rd_entry0_sat_l(a,b,W)⟫

theoremₛ Less_d.asymm (h : Less_d W p q) (o : Order W U)
    (pu : M.MemberSubset p U) (qu : M.MemberSubset q U) : ¬ Less_d W q p := by
  obtain ⟨b,bq,bp,f⟩ := h
  rintro ⟨a,ap,aq,g⟩
  exact o.asymm (pu _ ap) (qu _ bq) (f _ ap aq) (g _ bq bp)

theoremₛ Less_d.trans (h : Less_d W p q) (g : Less_d W q r) (o : Order W U)
    (pu : M.MemberSubset p U) (qu : M.MemberSubset q U) (ru : M.MemberSubset r U) :
    Less_d W p r := by
  classical
  obtain ⟨a,aq,ap,f⟩ := h
  obtain ⟨b,br,bq,k⟩ := g
  have au := qu _ aq
  have bu := ru _ br
  rcases o.cmp au bu with eq|ab|ba
  · subst a; exact (bq aq).elim
  · have bp : ¬ M.mem b p := fun bp => o.asymm au bu ab (f b bp bq)
    refine ⟨b,br,bp,?_⟩
    intro z zp zr
    exact (Classical.em (M.mem z q)).elim (fun zq => k z zq zr)
      (fun zq => o.trans (pu _ zp) au bu (f _ zp zq) ab)
  · have ar : M.mem a r := Classical.byContradiction fun ar => o.asymm bu au ba (k a aq ar)
    refine ⟨a,ar,ap,?_⟩
    intro z zp zr
    exact (Classical.em (M.mem z q)).elim
      (fun zq => o.trans (pu _ zp) bu au (k z zq zr) ba) (fun zq => f z zp zq)

theoremₛ Order.code (Z : M.Models ZF) (h : Order W U) :
    ∃ R, M.IsSetCodedWellOrder (pairs Z) R U ∧
      ∀ x y, Rd_entry_d x y R ↔ M.mem x U ∧ M.mem y U ∧ Rd_entry_d x y W := by
  let I := pairs Z
  obtainₛ R, rel, read := ⟪x, y ∈ U | rd_entry0_sat_l(x,y,W)⟫ using I
  refine ⟨R,⟨⟨rel.1,⟨fun x hx xx => h.irr x hx ((read x x).mp xx).2.2,?_⟩,?_⟩,?_⟩,read⟩
  · intro x hx y hy z hz xy yz
    exact (read x z).mpr ⟨hx,hz,h.trans hx hy hz ((read x y).mp xy).2.2 ((read y z).mp yz).2.2⟩
  · intro x hx y hy
    rcases h.cmp hx hy with rfl|xy|yx
    · exact .inl (fun _ => Iff.rfl)
    · exact .inr (.inl ((read x y).mpr ⟨hx,hy,xy⟩))
    · exact .inr (.inr ((read y x).mpr ⟨hy,hx,yx⟩))
  · intro T sub ne
    obtain ⟨x,xt,m⟩ := h.least T sub ne
    exact ⟨x,xt,fun y yt => (m y yt).elim (fun e => .inl (e ▸ fun _ => Iff.rfl))
      (fun xy => .inr ((read x y).mpr ⟨sub _ xt,sub _ yt,xy⟩))⟩

theoremₛ Order.rank (Z : M.Models ZF) (h : Order W U) :
    ∃ δ f, M.IsOrdinal δ ∧ M.IsSetBijectionFromTo (pairs Z) f U δ ∧
      ∀ x y i k, Rd_entry_d x i f → Rd_entry_d y k f → (Rd_entry_d x y W ↔ M.mem i k) := by
  let I := pairs Z
  obtain ⟨R,wo,read⟩ := h.code Z
  obtain ⟨δ,r,_⟩ := ZF.wellOrderType_existsUnique Z I wo
  have ord := r.isOrdinal Z I wo
  obtain ⟨f,k,ran⟩ := r
  have fn : M.IsSetFunctionFromTo I f U δ := ⟨k.1,k.2.1,fun x hx => by
    obtain ⟨y,xy⟩ := (k.2.1 x).mp hx
    exact ⟨y,(ran y).mpr ⟨x,xy⟩,xy⟩⟩
  refine ⟨δ,f,ord,⟨⟨fn,k.isSetInjective Z I wo⟩,?_⟩,?_⟩
  · intro y hy
    obtain ⟨x,xy⟩ := (ran y).mp hy
    exact ⟨x,fn.input_mem_of_pairMember xy,xy⟩
  · intro x y i a xi ya
    exact (and_iff_right (fn.input_mem_of_pairMember ya)).symm.trans
      ((and_iff_right (fn.input_mem_of_pairMember xi)).symm.trans
      ((read x y).symm.trans (k.relation_iff_mem Z I wo xi ya)))

theoremₛ Order.parameters (Z : M.Models ZF) (hw : M.IsOmega ω) (h : Order W U)
    (ne : ∃ p, M.mem p A)
    (fam : ∀ p, M.mem p A → Finite_d (pairs Z) ω p ∧ M.MemberSubset p U) :
    ∃ p, M.mem p A ∧ ∀ q, M.mem q A → p = q ∨ Less_d W p q := by
  let I := pairs Z
  obtain ⟨δ,F,od,f,rel⟩ := h.rank Z
  obtainₛ P, pow := ⟪𝒫(δ)⟫
  obtainₛ D, read := ⟪r ∈ P | ∃ p ∈ A, Ev_image_d(F,p,r)⟫ using I
  have get p (pa : M.mem p A) : ∃ r, M.mem r D ∧ Ev_image_d I F p r := by
    obtain ⟨r,im⟩ := ev_image_l I Z f.1.1 (fam p pa).2
    exact ⟨r,(read r).mpr ⟨(pow r).mpr (Ev_image_d.sub_l I im f.1.1),p,pa,im⟩,im⟩
  obtain ⟨p₀,h₀⟩ := ne
  obtain ⟨r,rd,min⟩ := op_least_l Z I hw od
    ((get p₀ h₀).imp fun _ h => h.1) (by
      intro v vd
      obtain ⟨vp,q,qa,im⟩ := (read v).mp vd
      exact ⟨Ev_image_d.finite_l I im Z hw f.1.1 (fam _ qa).2 (fam _ qa).1,(pow v).mp vp⟩)
  obtain ⟨_,p,pa,pr⟩ := (read r).mp rd
  have edge {x y l v} (im : Ev_image_d I F l v) (xy : Rd_entry_d x y F) :
      M.mem x l ↔ M.mem y v := by
    refine ⟨fun xl => (im y).mpr ⟨x,xl,xy⟩,?_⟩
    intro yv
    obtain ⟨z,zl,zy⟩ := (im y).mp yv
    exact f.1.2 z x y zy xy ▸ zl
  refine ⟨p,pa,?_⟩
  intro q qa
  obtain ⟨v,vd,qv⟩ := get q qa
  rcases min v vd with eq|⟨l,lv,lr,small⟩
  · subst v
    left
    apply Z.1.eq_of_same_members
    intro x
    by_cases xu : M.mem x U
    · obtain ⟨y,_,xy⟩ := f.1.1.2.2 x xu
      exact (edge pr xy).trans (edge qv xy).symm
    exact ⟨fun xp => (xu ((fam _ pa).2 x xp)).elim,fun xq => (xu ((fam _ qa).2 x xq)).elim⟩
  · obtain ⟨b,bq,bl⟩ := (qv l).mp lv
    refine .inr ⟨b,bq,fun bp => lr ((edge pr bl).mp bp),?_⟩
    intro z zp zq
    obtain ⟨i,_,zi⟩ := f.1.1.2.2 _ ((fam _ pa).2 _ zp)
    exact (rel z b i l zi bl).mpr (small i ((edge pr zi).mp zp) (fun iv => zq ((edge qv zi).mpr iv)))

end InfinitaryCombinatorics.Jensen.Fine
