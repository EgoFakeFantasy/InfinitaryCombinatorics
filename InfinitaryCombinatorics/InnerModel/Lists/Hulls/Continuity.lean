import InfinitaryCombinatorics.InnerModel.Lists.Hulls.Window

/-! # Continuity of nested hulls

Both operations are finitary. At a limit take the union twice,
including the higher witnesses before forming the lower hull.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.Internal
universe u
variable {M : Structure.{u}}


variable {X F G s D p q i j U V H K A B z : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K₀" => ZF.models_kpi_l Z

include Z in
theoremₛ directed_closed
    (P : M.Domain → M.Domain → Prop) (oi : M.IsOrdinal i)
    (mono : ∀ {a b V W}, P a V → P b W → M.MemberSubset a b → M.MemberSubset V W)
    (closed : ∀ {a V}, M.mem a i → P a V → Ra_tclosed_d X G V)
    (read : ∀ x, M.mem x H ↔ ∃ a, M.mem a i ∧ ∃ V, P a V ∧ M.mem x V) :
    Ra_tclosed_d X G H := by
  have up {a b V W} (ai : M.mem a i) (bi : M.mem b i) (u : P a V) (v : P b W) :
      ∃ t, M.mem t i ∧ ∃ R, P t R ∧ M.MemberSubset V R ∧ M.MemberSubset W R := by
    rcases oi.compare_eq_l Z.1 ai bi with e | lt | gt
    · subst b
      exact ⟨a,ai,V,u,fun _ h => h,mono v u (fun _ h => h)⟩
    · exact ⟨b,bi,W,v,mono u v ((oi.mem bi).transitive _ lt),fun _ h => h⟩
    · exact ⟨a,ai,V,u,fun _ h => h,mono v u ((oi.mem ai).transitive _ gt)⟩
  refine ⟨?_,?_,?_⟩
  · intro x xh
    haveₛ⟨a,ai,V,p,xv⟩ := (read x).mp xh
    exact (closed ai p).1 x xv
  · intro o x y z xh yh zh t eval
    haveₛ⟨a,ai,V,p,xv⟩ := (read x).mp xh
    haveₛ⟨b,bi,W,r,yw⟩ := (read y).mp yh
    haveₛ⟨c,ci,D,l,zd⟩ := (read z).mp zh
    haveₛ⟨d,di,E,m,ve,we⟩ := up ai bi p r
    haveₛ⟨e,ei,L,n,el,dl⟩ := up di ci m l
    exact (read t).mpr ⟨e,ei,L,n,(closed ei n).2.1 o x y z
      (el _ (ve _ xv)) (el _ (we _ yw)) (dl _ zd) t eval⟩
  · intro x xh y xy
    haveₛ⟨a,ai,V,p,xv⟩ := (read x).mp xh
    exact (read y).mpr ⟨a,ai,V,p,(closed ai p).2.2 _ xv _ xy⟩

variable (cl : Rd_closed_d X)
    (ff : M.IsSetFunctionFromTo I F X X)
    (px : M.mem p X) (ix : M.MemberSubset i X) (lim : M.IsLimitOrdinal i)
include cl ff px ix lim

theoremₛ high_limit (u : Ra_thull_d X F i p p U) :
    ∀ x, M.mem x U ↔ ∃ a, M.mem a i ∧ ∃ V, Ra_thull_d X F a p p V ∧ M.mem x V := by
  obtainₛ E,read := ⟪x ∈ X | ∃ a ∈ i, ∃ V, Ra_thull_d(X,F,a,p,p,V) ∧ x ∈ V⟫
  have eq x : M.mem x E ↔ ∃ a, M.mem a i ∧ ∃ V, Ra_thull_d X F a p p V ∧ M.mem x V :=
    (read x).trans ⟨And.right,fun h => ⟨by
      haveₛ⟨_,_,_,v,xv⟩ := h
      exact v.2.2.2.1.1 _ xv,h⟩⟩
  have ex a (ai : M.mem a i) := ra_thull_exists_l Z cl ff
    (show M.MemberSubset a X from fun z h => ix z (lim.1.transitive _ ai z h)) px px
  have ce := directed_closed Z (fun a V => Ra_thull_d X F a p p V) lim.1
    (fun v w ab => high_mono v w ab w.2.1) (fun _ v => v.2.2.2.1) eq
  have ie : M.MemberSubset i E := by
    intro a ai
    haveₛ⟨b,bi,ab⟩ := lim.2.2 a ai
    haveₛ⟨V,v⟩ := ex b bi
    exact (eq a).mpr ⟨b,bi,V,v,v.1 _ ab⟩
  haveₛ⟨a,ai⟩ := lim.2.1
  haveₛ⟨V,v⟩ := ex a ai
  have pe := (eq p).mpr ⟨a,ai,V,v,v.2.1⟩
  refine fun x => ⟨fun xu => (eq x).mp (u.2.2.2.2 E ie pe pe ce _ xu),?_⟩
  rintro ⟨b,bi,W,w,xw⟩
  exact high_mono w u (lim.1.transitive _ bi) u.2.1 _ xw

variable (fg : M.IsSetFunctionFromTo I G X X)
    (sx : M.MemberSubset s X) (dx : M.MemberSubset D X)
include fg sx dx

theoremₛ WindowHull.limit (h : WindowHull (M := M) X G F s D p i H) :
    ∀ x, M.mem x H ↔ ∃ a, M.mem a i ∧ ∃ K, WindowHull (M := M) X G F s D p a K ∧ M.mem x K := by
  obtainₛ E,read := ⟪x ∈ X | ∃ a ∈ i, ∃ K, WindowHull(X,G,F,s,D,p,a,K) ∧ x ∈ K⟫
  have eq x : M.mem x E ↔ ∃ a, M.mem a i ∧ ∃ K, WindowHull (M := M) X G F s D p a K ∧ M.mem x K :=
    (read x).trans ⟨And.right,fun t => ⟨by
      haveₛ⟨_,_,_,v,xv⟩ := t
      exact v.closed.1 _ xv,t⟩⟩
  have ex a (ai : M.mem a i) := window_exists Z cl fg ff sx dx px
    (show M.MemberSubset a X from fun z h => ix z (lim.1.transitive _ ai z h))
  have ce := directed_closed Z (fun a K => WindowHull (M := M) X G F s D p a K) lim.1
    (fun v w ab => v.mono w ab) (fun _ v => v.closed) eq
  intro x
  refine ⟨fun xh => (eq x).mp ?_,?_⟩
  · haveₛ⟨U,u,lo⟩ := h
    haveₛ⟨a,ai⟩ := lim.2.1
    haveₛ⟨K,V,v,k'⟩ := ex a ai
    have ke z (zk : M.mem z K) := (eq z).mpr ⟨a,ai,K,⟨V,v,k'⟩,zk⟩
    apply lo.2.2.2.2 E (fun z hz => ke _ (k'.1 z hz)) (fun z hz => ke _ (k'.2.1 z hz)) _ ce _ xh
    intro z zu
    haveₛ⟨b,bi,W,w,zw⟩ := (high_limit Z cl ff px ix lim u z).mp zu
    haveₛ⟨L,Q,q,t⟩ := ex b bi
    exact (eq z).mpr ⟨b,bi,L,⟨Q,q,t⟩,t.2.2.1 _ (high_mono w q (fun _ e => e) q.2.1 _ zw)⟩
  rintro ⟨a,ai,K,v,xk⟩
  exact v.mono h (lim.1.transitive _ ai) _ xk

end InfinitaryCombinatorics.DoddJensen.Guessing
