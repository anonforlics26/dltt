{-# OPTIONS --safe #-}
open import Base

private
  variable
    ℓ ℓ' : Level


module _ {Δ Δ' 𝓙 : sply ℓ} where
  sply-conv : Δ ≡ Δ'
    → Δ ⊩ 𝓙
    → Δ' ⊩ 𝓙
  sply-conv p δ = δ ∘ subst (_⊩ Δ) p (id Δ)


module _ {Δ Δ' 𝓙 : sply ℓ} where
  type-checking : (m n : ℕ) → m ≡ n
    → Δ ^ m ⨾ Δ' ⊩ 𝓙
    → Δ ^ n ⨾ Δ' ⊩ 𝓙
  type-checking m n p δ = δ ∘ subst (λ a → Δ ^ a ⊩ Δ ^ m) p (id _) ⨾ᶠ id _


module _ {Δ : sply ℓ}
  where
  explaw : (m n : ℕ) → (Δ ^ m ⨾ Δ ^ n) ⊩ Δ ^ (m + n)
  explaw zero n = unitl _
  explaw (suc m) n = id Δ ⨾ᶠ explaw m n ∘ assoc' _ _ _

  ^exp : {𝓙 : sply ℓ} (m n : ℕ)
    → Δ ^ (m + n) ⊩ 𝓙
    → Δ ^ m ⨾ Δ ^ n ⊩ 𝓙
  ^exp m n δ =  δ ∘ explaw m n

  splyadd : {m n : ℕ} →  Δ ^ (m + n) ⊩ Δ ^ m ⨾ Δ ^ n
  splyadd {m = zero} {n} = unitl' _
  splyadd {m = suc m} {n} = assoc _ _ _ ∘ id _ ⨾ᶠ splyadd {m = m} {n}



-- module _ 
--   {Δ₀ Δ₁ : sply ℓ}
--   where
--   Cutproof : {A B : ltyp ℓ}
--     {a : A ．}{b : B ．}
--     → (Δ₀ ⊩ a ∶ A)
--     → ({x : A ．} → (x ∶ A ⨾ Δ₁ ⊩ b ∶ B))
--     → (Δ₀ ⨾ Δ₁ ⊩ b ∶ B)
--   Cutproof {A = A} {B} {b} δ₀ δ₁ = {!!}


module _ {A B : ltyp ℓ}
  {Δ₀ Δ₁ : sply ℓ}
  {b : B ．} {a : A ．}
  where
  Cut :
    (Δ₀ ⊩ a ∶ A)
    → ({x : A ．} → (x ∶ A ⨾ Δ₁ ⊩ b ∶ B))
    → (Δ₀ ⨾ Δ₁ ⊩ b ∶ B)
  Cut δ₀ δ₁ = δ₁ {x = a} ∘ δ₀ ⨾ᶠ id Δ₁

  Cut^ : {m : ℕ}
    → (Δ₀ ⊩ a ∶ A)
    → ({x : A ．} → ((x ∶ A) ^ m ⨾ Δ₁ ⊩ b ∶ B))
    → (Δ₀ ^ m ⨾ Δ₁ ⊩ b ∶ B)
  Cut^ {m} δ₀ δ₁ = δ₁ {x = a} ∘ ⊩^ m δ₀ ⨾ᶠ id Δ₁





module _ {A : ltyp ℓ} {B : A ⇒ ltyp}
  {Δ₀ Δ₁ : sply ℓ} {m : ℕ}
  {b : (x : A ．) → B x ．} {a : A ．}
  where

  SubstLemma :
      (Δ₀ ⊩ a ∶ A)
    → ({x : A ．} → (x ∶ A) ^ m ⨾ Δ₁ ⊩ b x ∶ B x)
    → (Δ₀ ^ m ⨾ Δ₁ ⊩ b a ∶ B a)
  SubstLemma δ₀ δ₁ = δ₁ {x = a} ∘ ⊩^ m δ₀ ⨾ᶠ id Δ₁


