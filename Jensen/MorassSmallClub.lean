import MorassHereditaryLayer

/-! # Club many layers with all the required injections

Every graph on ordinals below the regular bound belongs to the
hereditarily small layer. Close under the stages of its first
appearance, then take limit points.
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

theoremₛ Base.closure_points (base : Base Z ω θ)
    {P : M.Domain → M.Domain → Prop}
    (read : ∀ x y, Rd_entry_d x y R ↔ M.mem x θ ∧ M.mem y θ ∧ P x y)
    (total : ∀ x, M.mem x θ → ∃ y, M.mem y θ ∧ P x y) :
    ∃ C, Oc_club_d θ C ∧ ∀ β, M.mem β C → M.mem β θ ∧
      M.IsLimitOrdinal β ∧ ∀ x, M.mem x β → ∃ y, M.mem y β ∧ P x y := by
  let I := pairs Z
  let ρ : Env M 1 := ⟨fun _ => R,fun _ => R⟩
  let φ : BinarySchema 1 := {code :=
    closedₛ (rd_entry0_m (.bound 1) .newest (.bound 2))}
  have val i j : φ.denote ρ i j ↔ Rd_entry_d i j R := readₛ rd_entry0_sat_l Z.1 ..
  obtain ⟨F,f,spec⟩ := ZFC.uniformize_formula_l I base.choice φ ρ (X := θ) (Y := θ)
    (fun i ik => (total i ik).imp fun j v =>
      ⟨v.1,(val _ _).mpr ((read _ _).mpr ⟨ik,v⟩)⟩)
  obtain ⟨C,c,pts⟩ := oc_fn_club_l I Z base.hw base.wk base.reg
    (fn0_of_function_l (ZF.modelsKP Z) f)
  refine ⟨C,c,?_⟩
  intro i m
  obtain ⟨ik,lim,k⟩ := (pts i).mp m
  refine ⟨ik,lim,?_⟩
  intro l li
  obtain ⟨j,_,e⟩ := f.2.2 _ (base.ord.transitive _ ik _ li)
  exact ⟨j,k _ _ li e,((read _ _).mp ((val _ _).mp (spec _ _ e))).2.2⟩

theoremₛ small_layer_club_of_bound (top : Base Z ω θ) (kt : M.mem κ θ)
    (wk : M.mem ω κ) (bound : ∀ x, M.mem x θ → M.CardinalLessOrEqual (pairs Z) x κ)
    (all : ∀ x : M.Domain, L_d x) :
    ∃ C, Oc_club_d θ C ∧ ∀ β, M.mem β C → SmallLayer_d (pairs Z) ω κ β := by
  let I := pairs Z
  obtain ⟨U,L,l⟩ := layer_ex Z top.ord (top.ord.transitive _ top.wk)
  have her := hereditary_layer top all l
  have un := l.limit (top.hw.isOrdinal (ZF.modelsKP Z)) top.wk top.lim
  obtainₛ R, _rel, read := ⟪x, y ∈ θ | κ ∈ y ∧
    ∃ V N, Layer_d(ω,y,V,N) ∧ ∃ f ∈ V, Formula.satisfies_isInjectionFromTo_iff(f,x,κ)⟫ using I
  obtain ⟨C,club,pts⟩ := top.closure_points read (by
    intro x xt
    obtain ⟨f,inj⟩ := bound x xt
    have sub := (l.stage top.hw).2.2.2.sub
    have fu := her.relation top l (sub _ xt) (sub _ kt) (f := f) (by
      intro p m
      obtain ⟨a,b,k⟩ := inj.1.1.1 p m
      have e : M.PairMember I a b f := ⟨p,k,m⟩
      exact ⟨a,inj.1.input_mem_of_pairMember e,b,inj.1.output_mem_of_pairMember e,k⟩)
    obtain ⟨α,A,Q,h,g,fa⟩ := (un.points f).mp fu
    obtain ⟨y,yt,ky,ay⟩ := higher Z top.lim kt h
    obtain ⟨V,N,v⟩ := layer_ex Z (top.ord.mem yt)
      ((top.ord.mem yt).transitive _ ((top.ord.mem yt).transitive _ ky _ wk))
    exact ⟨y,yt,ky,V,N,v,f,(g.grows v top.hw ay).1 _ fa,inj⟩)
  refine ⟨C,club,?_⟩
  intro β m
  obtain ⟨_,lim,k⟩ := pts _ m
  obtain ⟨a,ab⟩ := lim.2.1
  obtain ⟨y,yb,ky,_⟩ := k _ ab
  have kb := lim.1.transitive _ yb _ ky
  obtain ⟨V,N,v⟩ := layer_ex Z lim.1
    (lim.1.transitive _ (lim.1.transitive _ kb _ wk))
  refine ⟨kb,lim,V,N,v,?_⟩
  intro t tb
  obtain ⟨i,ib,_,W,Q,w,f,fw,inj⟩ := k _ tb
  exact ⟨f,(w.grows v top.hw ib).1 _ fw,inj⟩

theoremₛ small_layer_club (base : Base Z ω κ) (ht : M.IsHartogsNumber (pairs Z) θ κ)
    (all : ∀ x : M.Domain, L_d x) :
    ∃ C, Oc_club_d θ C ∧ ∀ β, M.mem β C → SmallLayer_d (pairs Z) ω κ β := by
  obtain ⟨kt,top⟩ := base.next ht
  exact small_layer_club_of_bound top kt base.wk
    (fun x xt => (ht.2 x (ht.1.mem xt)).mp xt) all

theoremₛ small_limit_club (base : Base Z ω κ) (ht : M.IsHartogsNumber (pairs Z) θ κ)
    (all : ∀ x : M.Domain, L_d x) :
    ∃ D, Oc_club_d θ D ∧ ∀ β, M.mem β D → SmallLimit_d (pairs Z) ω κ β := by
  let I := pairs Z
  obtain ⟨_,top⟩ := base.next ht
  obtain ⟨C,club,sm⟩ := small_layer_club base ht all
  obtainₛ R, _rel, read := ⟪x, y ∈ θ | x ∈ y ∧ y ∈ C⟫ using I
  obtain ⟨D,d,pts⟩ := top.closure_points read (by
    intro x xt
    obtain ⟨y,yt,yc,xy⟩ := (Square.club_iff.mpr club).2.1 _ xt
    exact ⟨y,yt,xy,yc⟩)
  refine ⟨D,d,?_⟩
  intro β m
  obtain ⟨_,lim,k⟩ := pts _ m
  obtain ⟨a,ab⟩ := lim.2.1
  obtain ⟨y,yb,_,yc⟩ := k _ ab
  refine ⟨lim.1.transitive _ yb _ (sm _ yc).1,lim.1,?_⟩
  intro x xb
  obtain ⟨t,tb,xt,tc⟩ := k _ xb
  exact ⟨t,tb,xt,sm _ tc⟩

end InfinitaryCombinatorics.Jensen.Morass
