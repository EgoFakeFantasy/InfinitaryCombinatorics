import InfinitaryCombinatorics.InnerModel.Lists.Hulls.ThinClub

/-! # Exact registration at grade zero

A weak copy below the row height recovers the whole trace at that very row.
将弱坍塌压到当前行的高度以下，就在这一行恢复整个截面。
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.Internal
universe u
variable {M : Structure.{u}}


variable {X F G s D p q i j U V H K A B z : M.Domain}
variable {w χ μ β N δ t a b c r d Y T R W E ξ l x y : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K₀" => ZF.models_kpi_l Z

variable {P L g n o m : M.Domain}
variable {G' H' F' R' X' N' U' T' L' c' f h u v : M.Domain}

variable {S O Z' Q R₀ i' J : M.Domain}

variable {γ α η θ τ ρ : M.Domain}

include Z in
theoremₛ ThinCopy.register (hw : M.IsOmega w) (dst : ThinPair k w χ β P X A L G F)
    (col : ThinCopy k X A U N B b j)
    (win : WindowHull (M := M) X G F s D p l U)
    (wm : M.mem w μ) (reg : M.IsRegularCardinal I μ) (fil : Oc_club_filter_d μ P)
    (cd : Oc_club_d μ D) (cut : RegularCut (M := M) X β)
    (cb : M.mem χ β) (bu : M.mem β U) (mu : M.mem μ U)
    (os : M.IsOrdinal s) (cs : M.mem χ s) (sm : M.MemberSubset s μ)
    (ol : M.IsOrdinal l) (lc : M.mem l χ) (ox : M.IsOrdinal ξ)
    (seg : ∀ x, M.mem x ξ ↔ M.mem x β ∧ M.mem x U)
    (row : Accepts I χ μ P s ξ O) (trace : ClubTrace (M := M) X G F s μ p ξ l Y) :
    M.mem Y O := by
  haveₛ⟨t,T,ot,lt,⟨f,ft,fn,onto⟩,accept⟩ := row
  haveₛ⟨V,hi,lo⟩ := win
  have cl := lo.2.2.2.1
  have cc := col.fixed Z os.transitive lo.1 _ cs
  have xb := col.segment Z ox bu seg
  have mx := cl.1 _ mu
  haveₛ⟨ln,tr,top,E,ce,fix⟩ := col.club Z hw dst wm reg fil mu cd lo.2.1
  have tx := dst.order.trans_l Z
  have map := col.emb.delta_l Z ⟨b,col.ordinal,col.level⟩ tx
    ⟨χ,col.emb.inject.1.input_mem_of_pairMember cc⟩
  have bt := collapse_below Z col.ordinal ln map cut cb cc xb ot lt ft fn onto
  haveₛ⟨xn,num⟩ := col.local_numbers Z tx dst.weak cl cc ox seg
  have cx := (seg χ).mpr ⟨cb,lo.1 _ cs⟩
  haveₛ⟨W,step⟩ := ja_step_exists_l K₀ P N
  haveₛ⟨L',G',F',src,gw,fw⟩ := thin_pair Z hw ⟨b,col.ordinal,ln⟩ tr step ox xn cx num
  have pu := lo.2.2.1 _ hi.2.1
  haveₛ⟨q,qn,qp⟩ := col.onto.2 _ pu
  have m := col.compare Z hw dst src ⟨V,hi,lo⟩ os cs ol (fun _ _ xy => col.emb.member xy xb) qp
  have lm : M.MemberSubset l μ := fun _ h => sm _ (os.transitive _ cs _ ((os.mem cs).transitive _ lc _ h))
  have mn := (src.order.trans_l Z) μ (map.inject.1.input_mem_of_pairMember top)
  have mx' := tx μ mx
  have left := src.data Z (s := s) (fun _ h => mn _ (sm _ h)) mn qn (l := l) (fun _ h => mn _ (lm _ h))
  have right := dst.data Z (s := s) (fun _ h => mx' _ (sm _ h)) mx' (cl.1 _ pu) (l := l)
    (fun _ h => mx' _ (lm _ h))
  have read := (m.clubTrace Z hw wm reg left right ol ce fix
    (col.fixed Z ox.transitive (fun _ h => ((seg _).mp h).2))).mpr trace
  have inc : M.MemberSubset W T := fun x h =>
    (ja_value_equation_l K₀ lt x).mpr ⟨b,bt,N,ln,W,step,h⟩
  have nt := ja_value_mem_l K₀ bt ln lt
  haveₛ⟨z,zt,pack⟩ := pack_window Z (ja_value_closed_l K₀ ot lt).1 nt
    (inc _ gw) (inc _ fw) (ja_value_trans_l K₀ lt _ nt _ qn)
  exact accept Y (fun _ h => ((trace _).mp h).1) l lc z zt
    ⟨N,G',F',q,pack,left.closed,mn,qn,src.weak.function,fn0_of_function_l k left.high,read⟩

section
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

theoremₛ WindowSite.thin_traces (site : WindowSite k w χ μ β s P X)
    (pair : ThinPair k w χ β P X A L G F)
    (anchors : ∀ K, Rd_closed_d K → M.mem p K → M.mem β K ∧ M.mem μ K)
    (data : WindowData k X G F s μ p i)
    (stable : StableTail (M := M) X G F s p i μ β D)
    (board : TraceBoard I χ μ P s Z' Q)
    (oi : M.IsOrdinal i) (ic : M.MemberSubset i χ) (club : Oc_club_d β Y)
    (read : ∀ y, M.mem y Y ↔ ∃ j, M.mem j i ∧ WindowRow (M := M) X G F s D p β j y) :
    ListTraces I Q β Y := by
  intro ξ xb acc O xo
  haveₛ⟨l,li,U,u,seg⟩ := (read ξ).mp (club.1.2 _ xb acc)
  obtain ⟨bu,mu⟩ := anchors U u.closed.2.1 (by
    haveₛ⟨_,hi,lo⟩ := u
    exact lo.2.2.1 _ hi.2.1)
  haveₛ⟨N,B,b,j,col⟩ := pair.weak.collapse Z site.omega pair.order u.closed ⟨μ,mu⟩
  have ob := site.cut.1.1
  have cx : M.mem χ ξ := (seg _).mpr ⟨site.cb,by
    haveₛ⟨_,_,lo⟩ := u
    exact lo.1 _ site.cs⟩
  obtainₛ R,cut := ⟪x ∈ Y | x ∈ ξ⟫
  have row : WindowRow (M := M) X G F s D p β l ξ := ⟨U,u,seg⟩
  have proj := (stable.trace C data (oi.transitive _ li) (oi.mem li)
    (ob.transitive _ xb)).mp (row.trace Z oi li read cut)
  exact ⟨R,col.register Z site.omega pair u (site.wm C) site.regular site.filter stable.1 site.cut site.cb bu mu
    site.ordinal site.cs site.sm (oi.mem li) (ic _ li) (ob.mem xb) seg
    ((board.2 _ _ xo).2.2 cx) proj,cut⟩

end

end InfinitaryCombinatorics.DoddJensen.Guessing
