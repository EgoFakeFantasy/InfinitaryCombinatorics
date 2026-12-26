import InfinitaryCombinatorics.InnerModel.Lists.Hulls.Unavoidable

/-! # Adjoining a bounded prefix of a critical tail

The seed set consists of a variable background E and the points of
the column N with indices in [δ,i). The upper hull is unchanged.
Continuity in i uses only finitary closure of the lower hull.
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

set_predicate SeedSet / seedSet_m (N δ E i D) in M using e :=
  ⟪∀ z, z ∈ D ↔ z ∈ E ∨ ∃ a ∈ i, a ∉ δ ∧ rd_entry0_sat_l(a,z,N)⟫

set_predicate SeedHull / seedHull_m (X G F s p t N δ E i H) in M using e :=
  ⟪∃ D, SeedSet(N,δ,E,i,D) ∧ WindowHull(X,G,F,s,D,p,t,H)⟫

set_predicate AlwaysAt / alwaysAt_m (X G F s p t N δ μ x i) in M using e :=
  ⟪∀ E, Oc_club_d(μ,E) → ∀ H, SeedHull(X,G,F,s,p,t,N,δ,E,i,H) → x ∈ H⟫

end

variable {X F G s D p q i j U V H K A B z : M.Domain}
variable {w χ μ β N δ t a b c r d Y T R W E ξ l x y : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K₀" => ZF.models_kpi_l Z


theoremₛ SeedHull.closed (h : SeedHull (M := M) X G F s p t N δ E i H) : Ra_tclosed_d X G H := by
  haveₛ⟨_,_,t⟩ := h
  exact t.closed

theoremₛ SeedHull.mono (h : SeedHull (M := M) X G F s p t N δ E i H)
    (u : SeedHull (M := M) X G F s p t N δ A a K)
    (ea : M.MemberSubset E A) (ia : M.MemberSubset i a) : M.MemberSubset H K := by
  haveₛ⟨D,v,h⟩ := h
  haveₛ⟨B,w,u⟩ := u
  apply h.shrink u
  intro z zd
  exact (w z).mpr (((v z).mp zd).imp (ea z) fun e => e.imp fun y hy => ⟨ia _ hy.1,hy.2⟩)

variable (data : WindowData k X G F s μ p l) (tl : M.MemberSubset t l) (col : Fn0_d μ μ N)
include data tl col

theoremₛ seed_exists (δ : M.Domain) (em : M.MemberSubset E μ) :
    ∃ H, SeedHull (M := M) X G F s p t N δ E i H := by
  obtainₛ D,read := ⟪z ∈ μ | z ∈ E ∨ ∃ a ∈ i, a ∉ δ ∧ rd_entry0_sat_l(a,z,N)⟫
  have dm : M.MemberSubset D μ := fun z zd => ((read z).mp zd).1
  haveₛ⟨H,h⟩ := (data.restrictSeeds Z dm).window Z tl
  refine ⟨H,D,fun z => (read z).trans ⟨And.right,fun h => ⟨?_,h⟩⟩,h⟩
  exact h.elim (em z) fun e => e.elim fun _ u => (col.bound_l u.2.2).2

theoremₛ SeedHull.continuous (em : M.MemberSubset E μ) (li : M.IsLimitOrdinal i)
    (h : SeedHull (M := M) X G F s p t N δ E i H) (xh : M.mem x H) :
    ∃ a, M.mem a i ∧ ∃ K, SeedHull (M := M) X G F s p t N δ E a K ∧ M.mem x K := by
  obtainₛ A,read := ⟪x ∈ X | ∃ a ∈ i, ∃ K, SeedHull(X,G,F,s,p,t,N,δ,E,a,K) ∧ x ∈ K⟫
  have eq x : M.mem x A ↔ ∃ a, M.mem a i ∧ ∃ K, SeedHull (M := M) X G F s p t N δ E a K ∧ M.mem x K :=
    (read x).trans ⟨And.right,fun t => ⟨by
      haveₛ⟨_,_,_,v,xv⟩ := t
      exact v.closed.1 _ xv,t⟩⟩
  have ca := directed_closed Z (fun a K => SeedHull (M := M) X G F s p t N δ E a K) li.1
    (fun v w ab => v.mono w (fun _ h => h) ab) (fun _ v => v.closed) eq
  haveₛ⟨D,readD,U,u,lo⟩ := h
  haveₛ⟨a,ai⟩ := li.2.1
  haveₛ⟨K,B,readB,V,v,k'⟩ := seed_exists Z data tl col (i := a) δ em
  have ka z (zk : M.mem z K) := (eq z).mpr ⟨a,ai,K,⟨B,readB,V,v,k'⟩,zk⟩
  have uv := high_mono u v (fun _ z => z) v.2.1
  apply (eq x).mp
  apply lo.2.2.2.2 A (fun z h => ka _ (k'.1 z h)) _
    (fun z h => ka _ (k'.2.2.1 z (uv _ h))) ca _ xh
  intro z zd
  rcases (readD z).mp zd with ze | ⟨b,bi,bd,bz⟩
  · exact ka _ (k'.2.1 _ ((readB z).mpr (.inl ze)))
  haveₛ⟨c,ci,bc⟩ := li.2.2 b bi
  haveₛ⟨L,W,r,Q,q,m⟩ := seed_exists Z data tl col (i := c) δ em
  exact (eq z).mpr ⟨c,ci,L,⟨W,r,Q,q,m⟩,m.2.1 _ ((r _).mpr (.inr ⟨b,bc,bd,bz⟩))⟩

end InfinitaryCombinatorics.DoddJensen.Guessing
